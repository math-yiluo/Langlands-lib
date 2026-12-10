import Langlands.Covering.CentralCoverNormOneCuspidalPairing

/-! # Detection by the self-pairing on the norm-one covering quotient -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)

private local instance : MeasurableSpace E := borel E

local notation "H" => coverNormOneSubgroup π
local notation "Q" => CoverNormOneRationalQuotient hσ
local notation "ν" => coverNormOneQuotientMeasure hπ hσ
local notation "pair" => coverNormOnePairingIntegrand hσ

/-- An integrable norm-one self-pairing of a continuous rational-invariant function
is zero only when its restriction to the norm-one subgroup is zero. -/
def CoverNormOnePairingDetectionStatement : Prop :=
  ∀ (f : E → ℂ), Continuous f → IsLeftInvariantUnder σ.range f →
    Integrable (pair f f 1) ν → (∫ x, pair f f 1 x ∂ν) = 0 → ∀ x : H, f x.val = 0

theorem coverNormOnePairingDetection : CoverNormOnePairingDetectionStatement hπ hσ := by
  intro f hf hInv hInt hZero x
  let := borelSpace_coverNormOneRationalQuotient hπ hσ
  let := (coverNormOneQuotientMeasure_spec hπ hσ).2.1
  let I := pair f f 1
  let J (x : Q) := (I x).re
  have hJoint := continuous_coverNormOnePairingIntegrand hσ hf hf hInv hInv
  have hAtOne : Continuous (fun x : Q => (x, (1 : E))) :=
    continuous_id.prodMk continuous_const
  have hI : Continuous I := by
    simpa only [I, Function.comp_def] using hJoint.comp hAtOne
  have hJ : Continuous J := Complex.continuous_re.comp hI
  have hNormSq (y : Q) : J y = Complex.normSq (coverNormOneRationalRestriction hσ f y) := by
    change ((_ * _) : ℂ).re = _
    simp only [coverNormOneRationalRestriction, mul_one, Complex.mul_conj, Complex.ofReal_re]
  have hJNonneg : 0 ≤ᵐ[ν] J := Filter.Eventually.of_forall fun y => by
    rw [hNormSq]
    exact Complex.normSq_nonneg _
  have hJInt : Integrable J ν := hInt.re
  have hJZero : (∫ y, J y ∂ν) = 0 := by
    change (∫ y, RCLike.re (I y) ∂ν) = 0
    rw [integral_re (f := I) hInt]
    change (∫ y, pair f f 1 y ∂ν).re = 0
    rw [hZero, Complex.zero_re]
  have hJ_ae : J =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae hJNonneg hJInt).mp hJZero
  have hJ_eq : J = 0 := Measure.eq_of_ae_eq hJ_ae hJ continuous_const
  have h := congrFun hJ_eq (LeftCosetSpace.mk (coverNormOneRationalLift hσ).range x)
  change J _ = 0 at h
  rw [hNormSq, coverNormOneRationalRestriction_mk hσ hInv] at h
  exact Complex.normSq_eq_zero.mp h

end Langlands.Covering.CentralCover
