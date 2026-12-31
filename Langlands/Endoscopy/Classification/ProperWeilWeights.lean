import Langlands.Endoscopy.Classification.ProperPairCoordinates
import Langlands.Endoscopy.Classification.ProperLineQuotient

/-! # Weil character weights for the two ordered orbital formulas -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Packet.BlockProjection HarmonicAnalysis Parameter Parameter.LocalKind
open Langlands.Weil.Local Langlands.Correspondence
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
universe t v k i r o a
variable {p : ℕ} [Fact p.Prime] {F E : PadicField.{t} p}
local instance weightTopology (E : PadicField.{t} p) : TopologicalSpace E.Carrier :=
  E.canonicalTopologicalData.topology

/-- Only the pullbacks of the specified characters are used by the weights. -/
abbrev WeilWeights (E : PadicField.{t} p) (C : ECR.Catalog.{t,v,k}) :=
  ∀ η, C.character η → (localWeilGroup E →ₜ* ℂˣ)

namespace WeilWeights
variable {C : ECR.Catalog.{t,v,k}}

def pull (q : localWeilGroup E →* C.U) (hc : ∀ η, C.character η → Continuous (η.comp q)) :
    WeilWeights E C := fun η hη => ⟨η.comp q,hc η hη⟩

variable (e : ReciprocityCandidate E) (χ : localWeilGroup E →ₜ* ℂˣ)
    {X : Type t} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    {n : ℕ} (ι : X ≃ₜ* Langlands.GeneralLinear n E.Carrier)

def determinant : X →* ℂˣ :=
  ((LocalFactor.RankOne.fieldCharacter E e χ).toMonoidHom.comp
    Langlands.GeneralLinear.determinant).comp ι.toMulEquiv.toMonoidHom

theorem smooth : IsLocallyConstant fun x => (determinant e χ ι x : ℂ) := by
  have ho : IsOpen ((determinant e χ ι).ker : Set X) :=
    (AssemblyTwist.isOpen_ker_quasiCharacter E (LocalFactor.RankOne.fieldCharacter E e χ)).preimage
      ((E.canonicalTopologicalData.generalLinearDeterminant n).continuous.comp ι.continuous)
  exact (isLocallyConstant_of_isOpen_character_ker _ ho).comp Units.val

omit [IsTopologicalGroup X] in
theorem eval {x : X} {z : localWeilGroup E} (hz : reciprocityHom E e z = (ι x).det) :
    determinant e χ ι x = χ z := by
  change LocalFactor.RankOne.fieldCharacter E e χ (ι x).det = _
  rw [← hz]
  exact DFunLike.congr_fun (LocalFactor.RankOne.weilCharacter_fieldCharacter E e χ) z

theorem det_eq {q : localWeilGroup E →* C.U} {U : UnitChart E C}
    (hc : ∀ η, C.character η → Continuous (η.comp q)) (hu : U.Realizes e q)
    (η) (hη : C.character η) (b : C.Block)
    (j : X ≃ₜ* Langlands.GeneralLinear (C.dim b) E.Carrier) :
    determinant e (pull (C := C) q hc η hη) j = (U.single b j).detTwist η := by
  rw [U.det b j η hη]
  apply MonoidHom.ext
  intro x
  obtain ⟨z,hz⟩ := reciprocityHom_surjective E e (j x).det
  rw [eval e _ j hz]
  change η (q z) = η (U.units (j x).det)
  rw [← hz,hu]

end WeilWeights

namespace PacketTable
variable {K : Option (Quadratic (localWeilGroup F))} {x y : Key K}
    {B : PacketTable.{t,v,k,i,t,max t r,o} K} {D : B.Transfers.{t,v,k,i,t,max t r,o,a}}
    {R : D.Operators} {s : A (B.P x).I} {w : A (B.P y).I} {b : B.C.Block}
    {q q' : localWeilGroup E →* B.C.U}
    {U : UnitChart E B.C} {e : ReciprocityCandidate E}

/-- Changes of the Weil map invisible on the lines also preserve the weights,
even if the lines have a common kernel on the catalogue. -/
theorem LineDeterminants.pull_eq {ρ : ∀ b, ARep nonarchimedean (localWeilGroup E) (B.C.dim b)}
    (h : B.LineDeterminants ρ q) (h' : B.LineDeterminants ρ q') (hl : B.BoundedLines ρ)
    (e : ReciprocityCandidate E) (hs : Function.Surjective q)
    (hc : ∀ η, B.C.character η → Continuous (η.comp q))
    (hc' : ∀ η, B.C.character η → Continuous (η.comp q')) :
    WeilWeights.pull (C := B.C) q hc = WeilWeights.pull (C := B.C) q' hc' := by
  funext η hη
  apply DFunLike.ext
  intro z
  have hk : q z / q' z ∈ B.lineKernel := by
    apply (mem_lineKernel _).mpr
    intro b hb
    rw [map_div,h b hb,h' b hb,div_eq_one.mpr rfl]
  have he := MonoidHom.mem_ker.mp (h.trivial hl e (ContinuousMulEquiv.refl _) hs η (hc η hη) hk)
  rw [map_div,div_eq_one] at he
  exact he

namespace Transfers.FactorPair
open PacketTable.Transfers.Operators PacketTable.GeneralLinear
variable (A : D.FactorPair s w b) (T : SliceChart.{t,v,k,i,t,r,o,a} R A.presentation)
    {u : B.Presentation x} {C : SliceChart.{t,v,k,i,t,r,o,a} R u}
    (H : C.Single b) (j : (R.linear.group (B.C.dim b)).X ≃ₜ*
      Langlands.GeneralLinear (B.C.dim b) E.Carrier)

def weilWeight (e : ReciprocityCandidate E) (weights : WeilWeights E B.C) :
    SchwartzBruhat T.glSpace →ₗ[ℂ] SchwartzBruhat C.glSpace :=
  let χ := weights A.eta A.character
  let v : SchwartzBruhat (R.linear.group (B.C.dim b)).X →ₗ[ℂ]
      SchwartzBruhat (R.linear.group (B.C.dim b)).X :=
    { toFun := Character.weightedTest (WeilWeights.determinant e χ j) (WeilWeights.smooth e χ j)
      map_add' := by intro f g; ext z; exact mul_add _ _ _
      map_smul' := by intro c f; ext z; exact mul_left_comm _ _ _ }
  H.tests.symm.toLinearMap.comp (v.comp
    (((A.single T).tests.trans (testAtSize R.linear.group (B.twist_dim _ A.character b))).toLinearMap))

theorem weilWeight_eq (hc : ∀ η, B.C.character η → Continuous (η.comp q))
    (hu : U.Realizes e q) : A.weilWeight T H j e (WeilWeights.pull (C := B.C) q hc) =
      A.weight T H (U.single b j) := by
  apply LinearMap.ext
  intro f
  unfold weilWeight weight
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
  apply congrArg H.tests.symm
  ext x
  let g := testAtSize R.linear.group (B.twist_dim _ A.character b) ((A.single T).tests f)
  change (WeilWeights.determinant e (WeilWeights.pull (C := B.C) q hc A.eta A.character) j x : ℂ) * g x =
    ((U.single b j).detTwist A.eta x : ℂ) * g x
  rw [WeilWeights.det_eq e hc hu A.eta A.character b j]

end Transfers.FactorPair
end PacketTable
end Langlands.Endoscopy.Classification
