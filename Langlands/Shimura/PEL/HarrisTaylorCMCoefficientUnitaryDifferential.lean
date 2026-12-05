import Langlands.Shimura.PEL.HarrisTaylorCMCentralWeightsProof
import Langlands.Shimura.PEL.HarrisTaylorCMBettiGroupComparison
import Langlands.Shimura.PEL.HarrisTaylorCMComponentDifferential
import Langlands.Shimura.Unitary.SimilitudeNormOneRelativeCohomology
import Langlands.Shimura.Unitary.SimilitudeCohomologicalForms
import Langlands.Shimura.Coefficients.SimilitudeExponentialJet

/-! # The norm-one differential of the Harris CM coefficients

For an embedding of the coefficient field `K` into `ℂ`, the coefficient system `ℂ ⊗_K W` carries
two actions of the norm-one stabilizer pair. The relative cohomology of automorphic forms uses
the restrictions along the actual norm-one pair inclusion of the compact action
`coefficientKRepresentation` and of the Lie action `coefficientLie`. The ball forms use the
representation `cmHarrisUnitaryCoefficientRep` of the norm-one matrix group. This module shows
that the two compact actions agree and that the restricted Lie action is the differential of the
norm-one representation.
-/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "Gℝ" => HarrisRealGroup n I d
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "j" => (harrisArchimedeanInvolution n I d).unitaryInclusion
local notation "Wℂ" => ℂ ⊗[K] W

local instance cmHarrisCoefficientUnitaryFintypeEmb : Fintype I := Fintype.ofFinite I

omit [IsCMField F] [Module.Finite ℚ A] in
/-- On the real point with Harris matrix coordinate `y`, the coefficient representation of the
real points is the real coefficient representation of `y`. -/
theorem coefficientRepresentation_cmHarrisRealPoint (y : Gℝ) :
    D.coefficientRepresentation ρ (cmHarrisRealPoint D C y) = cmHarrisRealCoefficientRep D C ρ y := by
  change ((ρ.act ℂ) (D.rationalInvolution.towerPoints K ℂ
      (D.rationalInvolution.pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)
        (cmHarrisRealPoint D C y))) : Wℂ →ₗ[ℂ] Wℂ) =
    ((ρ.act ℂ) ((AlgebraInvolution.baseChangeTowerSimilitudes K ℂ D.rationalInvolution).toMonoidHom
      (D.rationalInvolution.pointsMap (Complex.ofRealAm.restrictScalars ℚ)
        (cmHarrisRealPoint D C y))) : Wℂ →ₗ[ℂ] Wℂ)
  rw [AlgebraInvolution.baseChangeTowerSimilitudes_toMonoidHom_eq_towerPoints]
  rfl

omit [IsCMField F] [Module.Finite ℚ A] in
/-- Along the actual norm-one pair inclusion, the compact coefficient action is the norm-one
coefficient representation. -/
theorem coefficientKRepresentation_actualUnitaryPairInclusion
    (k : harrisUnitaryCompact n I d) :
    D.coefficientKRepresentation C ρ ((D.actualUnitaryPairInclusion C).groupHom k) =
      cmHarrisUnitaryCoefficientRep D C ρ k.1 :=
  coefficientRepresentation_cmHarrisRealPoint D C ρ (j k.1)

/-- The complexified norm-one Lie algebra acting on the coefficients through the actual norm-one
pair inclusion. -/
def cmHarrisUnitaryCoefficientLie :
    HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ Wℂ :=
  (D.coefficientLie ρ).comp (D.actualUnitaryPairInclusion C).lieHom

/-- Two linear maps to a vector space agree if all linear functionals agree on them. -/
private theorem eq_of_forall_functional {V : Type} [AddCommGroup V] [Module ℂ V]
    {x y : V} (h : ∀ ℓ : V →ₗ[ℂ] ℂ, ℓ x = ℓ y) : x = y := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ (x - y)).mp fun ℓ => ?_
  rw [map_sub, h ℓ, sub_self]

/-- The real exponential direction: the restricted coefficient Lie action of a real norm-one
tangent is the derivative of the norm-one coefficient representation along its exponential. -/
private theorem hasDerivAt_cmHarrisUnitaryCoefficientLie_real (Y : HarrisUnitaryLieModel n I d)
    (ℓ : Wℂ →ₗ[ℂ] ℂ) (w : Wℂ) :
    HasDerivAt (fun t : ℝ => ℓ (cmHarrisUnitaryCoefficientRep D C ρ
        (harrisUnitaryExp n I d (t • Y)) w))
      (ℓ (cmHarrisUnitaryCoefficientLie D C ρ (HarrisUnitaryLieAlgebra.mk (Y : M)) w)) 0 := by
  obtain ⟨X, hX, hExp⟩ := cmHarris_pointsExp_normOne D C Y
  have h := D.hasDerivAt_pair_coefficientRepresentation_pointsExp C ρ X ℓ w
  have hL : cmHarrisUnitaryCoefficientLie D C ρ (HarrisUnitaryLieAlgebra.mk (Y : M)) =
      D.coefficientLie ρ ((1 : ℂ) ⊗ₜ[ℝ] X) := by
    change D.coefficientLie ρ ((D.complexLieChartEquiv C).symm
      (harrisUnitaryLieInclusion n I (HarrisUnitaryLieAlgebra.mk (Y : M)))) = _
    rw [hX]
  rw [hL]
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change ℓ (cmHarrisRealCoefficientRep D C ρ (j (harrisUnitaryExp n I d (t • Y))) w) =
    ℓ (D.coefficientRepresentation ρ (D.pointsExp C (t • X)) w)
  rw [← hExp t, ← coefficientRepresentation_cmHarrisRealPoint, cmHarrisRealPoint_chart]

/-- The restricted coefficient Lie action is the differential of the norm-one coefficient
representation. -/
theorem isHarrisUnitaryDifferential_cmHarrisUnitaryCoefficientLie [Module.Finite K W] :
    IsHarrisUnitaryDifferential (cmHarrisUnitaryCoefficientRep D C ρ)
      (cmHarrisUnitaryCoefficientLie D C ρ) := by
  obtain ⟨ξ, hξ, -⟩ := cmHarrisCoefficientCentralWeights D C ρ
  have hξ₁ := hξ.unitary
  have key : ξ.comp (harrisUnitaryLieInclusion n I) = cmHarrisUnitaryCoefficientLie D C ρ := by
    have hreal (Y : HarrisUnitaryLieModel n I d) :
        ξ.comp (harrisUnitaryLieInclusion n I) (HarrisUnitaryLieAlgebra.mk (Y : M)) =
          cmHarrisUnitaryCoefficientLie D C ρ (HarrisUnitaryLieAlgebra.mk (Y : M)) := by
      apply LinearMap.ext
      intro w
      apply eq_of_forall_functional
      intro ℓ
      exact (hξ₁ _ _ (isHarrisUnitaryTangent_exp Y) w ℓ).unique
        (hasDerivAt_cmHarrisUnitaryCoefficientLie_real D C ρ Y ℓ w)
    apply LieHom.ext
    intro X
    obtain ⟨Y, Z, rfl⟩ : ∃ Y Z : HarrisUnitaryLieModel n I d, X = HarrisUnitaryLieAlgebra.mk (Y : M) +
        (-Complex.I) • HarrisUnitaryLieAlgebra.mk (Z : M) :=
      exists_harrisUnitaryRealDirections X
    simp only [map_add, map_smul, hreal]
  rw [← key]
  exact hξ₁

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
