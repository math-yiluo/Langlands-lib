import Langlands.Ngo.Nonstandard.GlobalSectionChart
import Langlands.Ngo.Nonstandard.RationalJetCoordinates
import Langlands.Ngo.Hitchin.SectionSpaceProof
import Langlands.Ngo.DeltaCodimension.DiscFrames

/-! # Simultaneous rational coordinates for the marked Hitchin base -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u v w z
open CategoryTheory AlgebraicGeometry TensorProduct
open Langlands.Scheme.Modules Langlands.AlgebraicGeometry.Modules
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Nonstandard
open Hitchin Hitchin.JetFlat CameralJetCoordinates MarkedDisc

variable {k : Type u} [Field k] {X : Over (sp k)} {n : ℕ}
    (C : Over X.left) (δ : Fin n → FormalDisc X (𝟙 (sp k)))

/-- One presentation and one system of rational disc charts for all lengths. -/
structure RationalSectionChart where
  I : Type u
  [finite : Fintype I]
  τ : ∀ i, DiscTrivialization C (δ i) I
  V : Type u
  [add : AddCommGroup V]
  [mod : Module k V]
  [finV : Module.Finite k V]
  e : (schemeYoneda (sp k)).obj (aff k (Module.Free.ChooseBasisIndex k V)) ≅ base X C
  linear : ∀ N, IsLinearMap (AlgebraicClosure k)
    (geometricJets e (geometricDisc δ) (geometricChart δ τ) N)

namespace RationalSectionChart
attribute [local instance] finite add mod finV

variable {C δ} (R : RationalSectionChart C δ)
    (hd : Function.Injective (fun i => (δ i).point)) (N : ℕ)

section
variable [Fintype k]

def coordinates (R : RationalSectionChart C δ)
    (hd : Function.Injective (fun i => (δ i).point)) (N : ℕ) : CameralJetCoordinates X C n N :=
  ofRationalCharts R.e δ R.τ hd (R.linear N)

theorem ev (x : R.V) :
    (R.coordinates hd N).ev x =
      jetTuple (N := N) (RingHom.id k) spec_id_comp δ R.τ (groundSection R.e x) :=
  ofRationalCharts_ev R.e δ R.τ hd (R.linear N) x

theorem compatible (h : Function.Surjective (R.coordinates hd N).ev)
    (w₀ : (R.coordinates hd N).Index → k) :
    (R.coordinates hd N).Compatible h w₀ R.e :=
  ofRationalCharts_compatible R.e δ R.τ hd (R.linear N) h w₀

end

variable {ι : Type u} {E : ι → X.left.Modules} {r : ι → ℕ} (L : LinearStructure C E)
    {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (e : (schemeYoneda (sp k)).obj (aff k (Module.Free.ChooseBasisIndex k V)) ≅ base X C)
    (a : ∀ i, Frames E r (δ i))

/-- Read the arc in the original frame before extracting coefficients. -/
theorem linear_of_frames (hs : LinearSections L (representedSections e (AlgebraicClosure k))) :
    IsLinearMap (AlgebraicClosure k) (geometricJets e (geometricDisc δ)
      (geometricChart δ (fun i => framedChart L (δ i) (a i))) N) := by
  let φ := algebraMap k (AlgebraicClosure k)
  have h : sm φ ≫ 𝟙 (sp k) = Spec.algebraMap k (AlgebraicClosure k) := Category.comp_id _
  have he : geometricJets e (geometricDisc δ)
      (geometricChart δ (fun i => framedChart L (δ i) (a i))) N =
      fun x => jetTuple (N := N) φ h δ (fun i => framedChart L (δ i) (a i))
        (representedSections e (AlgebraicClosure k) x) := by
    funext x
    exact tuple_extendChart φ h _ spec_id_comp φ h δ _ (RingHom.id_comp φ) _
  rw [he]
  exact framedTuple_linear L φ h δ a hs N

/-- Build a chart from coherent coefficient modules and frames on the discs. -/
theorem of_frames [IsProper X.hom] [Fintype ι] [∀ i, (E i).IsQuasicoherent]
    (hE : ∀ i, HasFiniteAffineSections (E i)) (a : ∀ i, Frames E r (δ i))
    (L : LinearStructure C E) : Nonempty (RationalSectionChart C δ) := by
  obtain ⟨_, _, _, _, ⟨e₀⟩⟩ := sectionSpace k X C E inferInstance hE L
  obtain ⟨β, _, e', hs⟩ := GlobalSectionChart.exists_linear e₀ L hE
  exact ⟨⟨Σ i, Fin (r i), fun i => framedChart L (δ i) (a i), β → k, e',
    fun N => linear_of_frames N L e' a (hs _)⟩⟩

/-- Twisting each component by a line power leaves its local rank unchanged. -/
def twistFrames (a : ∀ i, Frames E r (δ i)) (D : LineBundle X.left) (m : ι → ℕ)
    (t : ∀ i, LineFrame D (Over.mk (δ i).toCurve)) (i : Fin n) :
    Frames (fun j => tensorObj (E j) (tensorPow D.obj (m j))) r (δ i) :=
  fun j => a i j ≪≫ ((t i).contract (E j) (m j)).symm

variable (δ) in
theorem of_family [IsProper X.hom] {c : LineBundle X.left → Over X.left}
    (hc : IsLinearCoefficientFamily X c) (D : LineBundle X.left) :
    Nonempty (RationalSectionChart (c D) δ) := by
  classical
  obtain ⟨ι, hi, F, r, m, hr, _, hL⟩ := hc
  let _ := Fintype.ofFinite ι
  let a := fun i => chooseFrames (δ i) hr
  let t := fun i => (DeltaCodimension.DiscCover.lineFrame (δ i).toCurve D).some
  have coh := fun j => SectionCoordinates.coherent_twist (F j) (hr j) D (m j)
  let _ := fun j => (coh j).1
  exact of_frames (fun j => (coh j).2) (twistFrames a D m t) (hL D).some

end RationalSectionChart

namespace CameralChartData
attribute [local instance] affine finiteI characters cocharacters freeM finiteM freeN finiteN red
  group finiteΘ finiteP etale onto

/-- The twisted characteristic base admits rational coordinates simultaneously
for every jet length at the given rational discs. -/
theorem rationalSectionChart [IsProper X.hom] (H : CameralChartData.{u,v,w,z} X)
    (D : LineBundle X.left) : Nonempty (RationalSectionChart (H.E.twistedBase D) δ) := by
  have h := toralTwistLinearization.hasWeightedLinearization H.pin H.i H.E H.good H.preserves
  exact RationalSectionChart.of_family δ (h.isLinearCoefficientFamily X weightedTwist) D

end CameralChartData
end Langlands.Ngo.Nonstandard
