import Langlands.Endoscopy.EllipticSL2.MixedProductLiftedConorm

/-! # Comparing lifted decompositions at real and finite places -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J H X : Type*}
  {r : I ↪ RealPlace K} {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  {ρ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ}
  (hρ : ∀ i, (fun y => (ρ i y : ℂ)) ∈ smoothUnits (radicands r d i))

/-- Change the real presentation in a family of finite sums, retaining each finite test. -/
def compared (Q : X → LiftedTarget d (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ)
    (x : X) : LiftedTarget d (fun i => realAuxiliaryTests (ρ i)) S →₀ ℂ :=
  (Q x).mapDomain (compareTarget r hρ S)

theorem down_compared (Q : X → LiftedTarget d (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ)
    (x : X) :
    (compared hρ Q x).mapDomain (down r (classicalTests hρ) S) =
      (Q x).mapDomain (down r (genuine _) S) := by
  simp only [compared, ← Finsupp.mapDomain_comp, down_compareTarget]

namespace Lifts

variable [Fintype I] [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]
  {z : J → Points (radicands r d)} {π : H → J}
  (C : Lifts r W (genuine _) z π) (C' : Lifts r W (classicalTests hρ) z π)
  (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (χ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ)
  (θ : ∀ i, Torus (radicands r d i) →* ℂˣ) (s : I → ℝˣ)
  (hχ : ∀ i, IsChi (radicands r d i) (χ i))
  (hθ : ∀ i x, rootParameter (χ i) x * θ i (hilbertMap (radicands r d i) x) = 1)
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i x h, CompatibleOrbits (μ i) (dt i) (ν i x h))

abbrev genuineRow := root a t ν (globalSamples_regular r S d W) C.τ

abbrev auxiliaryRow := auxiliary a t ν ρ χ θ s (globalSamples_regular r S d W) C'.τ

include hu hν in
theorem genuineFormula : C.RealFormula (C.genuineRow a t ν) a t μ dt :=
  root_eq (globalSamples_regular r S d W) a t ν μ dt hu hν C.τ C.hτ

include hu hν hχ hθ in
theorem auxiliaryFormula : C'.RealFormula (C'.auxiliaryRow hρ a t ν χ θ s) a t μ dt := by
  let b : globalSamples r S d W → Pairs (radicands r d) :=
    fun v i => auxiliarySection _ (C'.τ v i)
  have hb : ∀ v, project (genuine _) ((roots ∘ b) v) = v.val := C'.hτ
  intro f v
  change auxiliary a t ν ρ χ θ s (globalSamples_regular r S d W) (units ∘ b) f v = _
  rw [auxiliary_eq _ _ _ _ _ _ _ hχ hθ b,
    root_eq _ a t ν μ dt hu hν _ hb, mul_assoc]
  congr 1
  change ((∏ i, liftSign (localStatement.2.1 (radicands r d i)).1
    (rootSection _ (hilbertMap _ (C'.τ v i))) : ℂˣ) : ℂ) *
    ((∏ i, auxiliaryMu (ρ i) (localStatement.2.1 (radicands r d i)).1
      (auxiliarySection _ (C'.τ v i)) : ℂˣ) : ℂ) = ((∏ i, ρ i (C'.τ v i) : ℂˣ) : ℂ)
  simp only [liftSign_section, Finset.prod_const_one, Units.val_one, one_mul, auxiliaryMu_section]

variable {N : Choices d S} (O O' : Quotients N)

include hu hν hχ hθ in
theorem agreement_compare (l : Source I S →₀ ℂ)
    (q : LiftedTarget d (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ) :
    LiftedAgreement r (genuine _) O C.σ (C.genuineRow a t ν) C.τ l q ↔
      LiftedAgreement r (classicalTests hρ) O' C'.σ (C'.auxiliaryRow hρ a t ν χ θ s) C'.τ l
        (q.mapDomain (compareTarget r hρ S)) := by
  rw [liftedAgreement_iff r _ O _ _ _ a t l μ dt C.hτ (C.genuineFormula a t ν μ dt hu hν),
    liftedAgreement_iff r _ O' _ _ _ a t l μ dt C'.hτ
      (C'.auxiliaryFormula hρ a t ν χ θ s hχ hθ μ dt hu hν)]
  simp only [← Finsupp.mapDomain_comp, down_compareTarget]

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

variable [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H]
  (hz : ∀ j i, (z j i).val.val.im = 0) (A : Measures hz)
  {L : QuasiSplitChart K} {G : GroupScheme (Spec (CommRingCat.of K))}
  {τ : G ≅ G} {D : TwistedInnerForm τ L} {B : EllipticEndoscopy L}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {m : B.Measures D ha} {f : Test G} {g : B.FunctionSpace D}
  {P : positiveTwistedCentre τ → Source I S →₀ ℂ}
  {Q : positiveTwistedCentre τ → LiftedTarget d (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ}

include hu hν hχ hθ in
theorem decomposes_compare :
    C.Decomposes O (C.genuineRow a t ν) a t μ dt hz A m f g P Q ↔
      C'.Decomposes O' (C'.auxiliaryRow hρ a t ν χ θ s) a t μ dt hz A m f g P (compared hρ Q) := by
  rw [C.decomposes_iff O _ a t μ dt (C.genuineFormula a t ν μ dt hu hν) hz A,
    C'.decomposes_iff O' _ a t μ dt (C'.auxiliaryFormula hρ a t ν χ θ s hχ hθ μ dt hu hν) hz A]
  simp only [down_compared]

variable [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
  (hc : C.Decomposes O (C.genuineRow a t ν) a t μ dt hz A m f g P Q ∨
    C'.Decomposes O' (C'.auxiliaryRow hρ a t ν χ θ s) a t μ dt hz A m f g P (compared hρ Q))
  (he : ∀ l, LiftedAgreement r (genuine _) O C.σ (C.genuineRow a t ν) C.τ (P l) (Q l) ∨
    LiftedAgreement r (classicalTests hρ) O' C'.σ (C'.auxiliaryRow hρ a t ν χ θ s) C'.τ
      (P l) (compared hρ Q l))

include hu hν hχ hθ hW hc he

theorem matchesTranslates_compare : MatchesTranslates m f g := by
  have h := hc.elim id (C.decomposes_compare hρ C' a t ν χ θ s hχ hθ μ dt hu hν O O' hz A).mpr
  refine C.matchesTranslates O _ a t μ dt (C.genuineFormula a t ν μ dt hu hν) hz A hW h fun l => ?_
  exact (he l).elim id (C.agreement_compare hρ C' a t ν χ θ s hχ hθ μ dt hu hν O O' (P l) (Q l)).mpr

open scoped CategoryTheory.MonObj in
theorem averagedMatching_compare (F : Inputs.{0}) {hG : IsConnectedReductive G}
    (hτ : IsQuasiSemisimple τ 1) (hreg : SplitRegular τ) (M : EllipticMeasures hG τ)
    (hf : IsTest hG f) (hg : B.TestFunction D g) :
    m.AveragedMatching M g f :=
  averaged F hτ hreg M m hf hg
    (C.matchesTranslates_compare hρ C' a t ν χ θ s hχ hθ «μ» dt hu hν O O' hz A hW hc he)

end Lifts
end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
