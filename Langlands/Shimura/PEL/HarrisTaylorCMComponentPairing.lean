import Langlands.Shimura.PEL.HarrisTaylorCMComponentDifferential
import Langlands.Shimura.Unitary.HarrisUnitaryQuotientHaarPairing

/-! # The finite-level Harris automorphic pairing from compact components -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct ComplexConjugate Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal Langlands.QuotientIntegration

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
  (χ : positiveRealScalars →* ℂˣ) {U : SmallCMLevel D}

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "ν" => (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "Forms" => fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ)
  (D.automorphicCharacterFiniteAction C z χ) Kf
local notation "πf" => D.automorphicCharacterLevelLieAction C z χ
  (D.positiveRealScalarStabilizer_ad C) Kf
local notation "Δ(" S "," i ")" => cmHarrisComponentLattice D C U ((S).archimedean i) ((S).finiteAdelic i)

local instance cmHarrisComponentPairingFintypeEmb : Fintype I := Fintype.ofFinite I

variable (S : CMHarrisCompactComponents D C U)

local instance cmHarrisComponentPairingFintypeIndex : Fintype S.index := @Fintype.ofFinite _ S.finite_index
local instance cmHarrisComponentPairingCompact (i : S.index) : CompactSpace (LeftQuotient (Δ(S, i))) := S.compact i

private theorem componentLattice_discrete (i : S.index) :
    IsDiscrete (Δ(S, i) : Set (HarrisUnitaryGroup n I d)) :=
  isDiscrete_iff_discreteTopology.mpr (S.discrete i)

local notation "B(" i ")" => harrisUnitaryQuotientHaarPairing (Δ(S, i)) (componentLattice_discrete D C S i)
local notation "F" => cmHarrisAutomorphicSmoothRestriction D C χ S

/-- Sum of the Haar pairings after restriction to the finitely many compact components. -/
def cmHarrisAutomorphicComponentPairing : Forms →ₗ[ℂ] Forms →ₗ⋆[ℂ] ℂ where
  toFun f :=
    { toFun g := ∑ i, B(i) (F f i) (F g i)
      map_add' g h := by simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' c g := by
        simp only [map_smul, Pi.smul_apply, map_smulₛₗ, Finset.smul_sum] }
  map_add' f g := by
    ext h
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, Pi.add_apply,
      Finset.sum_add_distrib]
  map_smul' c f := by
    ext h
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, Pi.smul_apply,
      RingHom.id_apply, Finset.smul_sum]

theorem cmHarrisAutomorphicComponentPairing_definite (f : Forms)
    (hf : cmHarrisAutomorphicComponentPairing D C χ S f f = 0) : f = 0 := by
  have hr := congrArg Complex.reCLM hf
  change Complex.reCLM (∑ i, B(i) (F f i) (F f i)) = Complex.reCLM 0 at hr
  rw [map_sum, map_zero] at hr
  have hnonneg (i : S.index) : 0 ≤ Complex.reCLM (B(i) (F f i) (F f i)) :=
    harrisUnitaryQuotientHaarPairing_re_nonneg _ _ _
  apply cmHarrisAutomorphicSmoothRestriction_injective D C χ S
  rw [map_zero]
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnonneg j).mp hr i (Finset.mem_univ _)
  exact harrisUnitaryQuotientHaarPairing_eq_zero_of_re_eq_zero _ _ _ h

/-- A real norm-one derivative on fixed-level forms is skew-adjoint for the
compact component pairing. -/
theorem cmHarrisAutomorphicComponentPairing_normOneDirectional (X : LinearMap.ker ν) (f g : Forms) :
    cmHarrisAutomorphicComponentPairing D C χ S (πf ((1 : ℂ) ⊗ₜ[ℝ] X.val) f) g =
      -cmHarrisAutomorphicComponentPairing D C χ S f (πf ((1 : ℂ) ⊗ₜ[ℝ] X.val) g) := by
  change ∑ i, B(i) (F (πf ((1 : ℂ) ⊗ₜ[ℝ] X.val) f) i) (F g i) =
    -(∑ i, B(i) (F f i) (F (πf ((1 : ℂ) ⊗ₜ[ℝ] X.val) g) i))
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cmHarrisAutomorphicSmoothRestriction_normOneDirectional D C χ S X f i,
    cmHarrisAutomorphicSmoothRestriction_normOneDirectional D C χ S X g i]
  exact harrisUnitaryQuotientHaarPairing_realRightAction _ _ _ _ _

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
