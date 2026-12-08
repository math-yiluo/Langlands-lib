import Langlands.Global.RankinSelberg.ComplexWhittakerSmoothExtension
import Langlands.Global.RankinSelberg.ComplexStandardCompactTransfer
import Langlands.Global.RankinSelberg.ComplexStandardCompactDirac
import Langlands.Global.RankinSelberg.ComplexStandardCompactFinite
import Langlands.Analysis.ProbabilityInvariantInversion

/-! # Compact orbit synthesis for the complex standard module -/

noncomputable section

open MeasureTheory Set Matrix
open scoped Matrix.Norms.Operator
open scoped Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open DerivativeSmoothVectors UnitaryFinitePolynomial
open ComplexStandardCompactBanach

universe uE

variable {n : ℕ}

local notation "G" n:max => Langlands.GeneralLinear n ℂ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "M" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "V" n:max ds:max => Automorphic.complexStandardKFinite n ds
local notation "D" n:max R:max => DerivativeSmoothVectors (matrixModel ℂ n) R
local notation:max "ε" n:max R:max => derivativeCLM (matrixModel ℂ n) R []
local notation:max "R₀" n:max ds:max => ComplexStandardCompactBanach.representation (n := n) ds

/-- The continuous unitary profile of a compact-finite complex standard vector. -/
def compactFiniteProfile (ds : List ComplexCharacterData) : V n ds →ₗ[ℂ] C(U n, ℂ) :=
  (compactRestriction ds).comp ((ComplexWhittakerSmoothExtension.finiteToSmooth (ds := ds)))

theorem compactFiniteProfile_apply (ds : List ComplexCharacterData) (v : V n ds) (k : U n) :
    compactFiniteProfile ds v k = v.val (Unitary.toUnits k) := rfl

theorem injective_compactFiniteProfile (ds : List ComplexCharacterData) :
    Function.Injective (compactFiniteProfile (n := n) ds) := by
  intro v w h
  have h' : embed ds ((ComplexWhittakerSmoothExtension.finiteToSmooth (ds := ds)) v) = embed ds ((ComplexWhittakerSmoothExtension.finiteToSmooth (ds := ds)) w) := Subtype.ext h
  apply Subtype.ext
  exact congrArg (fun u : complexStandardModule n ds => u.val) (embed_injective ds h')

theorem compactFiniteProfile_rep (ds : List ComplexCharacterData) (v : V n ds) (k x : U n) :
    compactFiniteProfile ds (complexStandardRep n ds k v) x = compactFiniteProfile ds v (x * k) := by
  rw [compactFiniteProfile_apply, compactFiniteProfile_apply, map_mul]
  rfl

private def inverseCompactProfile (ds : List ComplexCharacterData) : V n ds →ₗ[ℂ] C(U n, ℂ) :=
  (ContinuousMap.compCLM ℂ ℂ (⟨Inv.inv, continuous_inv⟩ : C(U n, U n))).toLinearMap.comp
    (compactFiniteProfile ds)

private theorem inverseCompactProfile_equivariant (ds : List ComplexCharacterData)
    (k x : U n) (v : V n ds) :
    inverseCompactProfile ds (complexStandardRep n ds k v) x =
      inverseCompactProfile ds v (k⁻¹ * x) := by
  change compactFiniteProfile ds (complexStandardRep n ds k v) x⁻¹ =
    compactFiniteProfile ds v (k⁻¹ * x)⁻¹
  rw [compactFiniteProfile_rep, _root_.mul_inv_rev, inv_inv]

/-- Convolution with a rescaled translate of a compact-finite standard vector
is again a compact-finite standard profile, with a bound on its image in a
jointly continuous Banach representation. -/
def ComplexStandardCompactOrbitSynthesisStatement : Prop :=
  ∀ (n : ℕ) (ds : List ComplexCharacterData)
    (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : G n →* (E →L[ℂ] E)) (f : V n ds →ₗ[ℂ] D n R),
    IsContinuousRepresentation R →
    IsSmoothGKIntertwiner ℂ n R (complexStandardRep n ds) (complexStandardLie n ds) f →
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
      ∀ (b : ℂ) (g : G n) (v w : V n ds), ∃ z : V n ds,
        compactFiniteProfile ds z =
          leftConvolution (Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n) (translatedProfile ds b g ((ComplexWhittakerSmoothExtension.finiteToSmooth (ds := ds)) v))
            (compactFiniteProfile ds w) ∧
        ‖ε n R (f z)‖ ≤
          C * Langlands.Archimedean.unitHeight (A := M n) g ^ d * (‖b‖ * ‖ε n R (f v)‖) * ‖compactFiniteProfile ds w‖

set_option maxHeartbeats 800000 in
theorem complexStandardCompactOrbitSynthesis : ComplexStandardCompactOrbitSynthesisStatement.{uE} := by
  intro n ds E _ _ _ R f hR hf
  classical
  let μ := Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n
  let : μ.IsInvInvariant := Langlands.Analysis.probabilityInvariantInversion (U n) μ
  let ρ := complexStandardRep n ds
  let e := (smoothKFinite ℂ n (R₀ n ds)).subtype.comp (compactFiniteEquiv ds).toLinearMap
  have he := isSmoothGKIntertwiner_compactFiniteEquiv (n := n) ds
  have hGK := isComplexGKModule_complexStandardModule n ds
  have hR₀ := ComplexStandardCompactBanach.isContinuousRepresentation (n := n) ds
  have hvalue (w : V n ds) : ε n (R₀ n ds) (e w) = embed ds ((ComplexWhittakerSmoothExtension.finiteToSmooth (ds := ds)) w) :=
    toSmooth_derivativeEquiv ds ((ComplexWhittakerSmoothExtension.finiteToSmooth (ds := ds)) w)
  obtain ⟨C, d, hC, hCd⟩ := exists_norm_le_unitHeight_pow ℂ n R hR
  have hHeight : Continuous (fun x : U n => Langlands.Archimedean.unitHeight (A := M n) (Unitary.toUnits x)) :=
    Langlands.Archimedean.continuous_unitHeight.comp (continuous_unitary_toUnits (N := n))
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hHeight.continuousOn
  let B := max 1 B₀
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hK (k : U n) : Langlands.Archimedean.unitHeight (A := M n) (Unitary.toUnits k) ≤ B := by
    have hk : |Langlands.Archimedean.unitHeight (A := M n) (Unitary.toUnits k)| ≤ B₀ := by
      simpa only [Real.norm_eq_abs] using hB₀ k (mem_univ k)
    exact (le_abs_self _).trans (hk.trans (le_max_right _ _))
  let A := C * B ^ d
  refine ⟨A, d, by dsimp [A]; positivity, fun b g v w => ?_⟩
  let S := FiniteVectors.orbitSubrepresentation ρ w
  let : FiniteDimensional ℂ S.toSubmodule := hGK.1 w
  let : Module.Free ℂ S.toSubmodule := Module.Free.of_divisionRing ℂ S.toSubmodule
  let basis : Module.Basis (Fin (Module.finrank ℂ S.toSubmodule)) ℂ S.toSubmodule :=
    Module.finBasis ℂ S.toSubmodule
  let τ := KFiniteDual.subMatrix S
  let wS : S.toSubmodule := ⟨w, FiniteVectors.self_mem_orbitSpan ρ w⟩
  let a := basis.equivFun wS
  let F := (inverseCompactProfile ds).comp (S.toSubmodule.subtype.comp basis.equivFun.symm.toLinearMap)
  have hF (k x : U n) (y : Fin (Module.finrank ℂ S.toSubmodule) → ℂ) :
      F (τ k *ᵥ y) x = F y (k⁻¹ * x) := by
    change inverseCompactProfile ds (S.toSubmodule.subtype (basis.equivFun.symm (τ k *ᵥ y))) x =
      inverseCompactProfile ds (S.toSubmodule.subtype (basis.equivFun.symm y)) (k⁻¹ * x)
    rw [← KFiniteDual.coordRep_apply, KFiniteDual.equivFun_symm_coordRep]
    exact inverseCompactProfile_equivariant ds k x (basis.equivFun.symm y : S.toSubmodule)
  have hFa (k : U n) : F a k = compactFiniteProfile ds w k⁻¹ := by
    change inverseCompactProfile ds (S.toSubmodule.subtype (basis.equivFun.symm (basis.equivFun wS))) k = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  obtain ⟨z, hz₁, hz₂⟩ := complexStandardCompactTransfer n ds (Carrier n ds)
    (R₀ n ds) e E R f hR₀ hR he hf _ τ F hF a g (b • v)
  refine ⟨z, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro x
    let ev := profileEval ds x
    let y := ε n (R₀ n ds) (e (b • v))
    let j : C(U n, G n) := ⟨fun k => Unitary.toUnits k * g,
      (continuous_unitary_toUnits (F := ℂ) (N := n)).mul continuous_const⟩
    let H (k : U n) := F a k • R₀ n ds (j k) y
    have hi : Integrable H μ := integrable_compactWeightedOrbit μ (R₀ n ds) hR₀ j (F a) y
    have hZ := congrArg ev hz₁
    change compactFiniteProfile ds z x = ev (∫ k, H k ∂μ) at hZ
    rw [← ev.integral_comp_comm hi] at hZ
    rw [hZ, leftConvolution_apply_kernel, ← integral_inv_eq_self
      (fun k => compactFiniteProfile ds w k * translatedProfile ds b g ((ComplexWhittakerSmoothExtension.finiteToSmooth (ds := ds)) v) (x * k⁻¹)) μ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    change ev (F a k • R₀ n ds (Unitary.toUnits k * g) (ε n (R₀ n ds) (e (b • v)))) =
      compactFiniteProfile ds w k⁻¹ * translatedProfile ds b g ((ComplexWhittakerSmoothExtension.finiteToSmooth (ds := ds)) v) (x * (k⁻¹)⁻¹)
    rw [map_smul, hFa, smul_eq_mul, inv_inv, translatedProfile_apply]
    congr 1
    rw [hvalue, map_smul ((ComplexWhittakerSmoothExtension.finiteToSmooth (ds := ds))), map_smul (embed ds),
      map_smul (R₀ n ds (Unitary.toUnits k * g)), map_smul ev, smul_eq_mul, representation_embed]
    change b * v.val (Unitary.toUnits x * (Unitary.toUnits k * g)) =
      b * v.val (Unitary.toUnits (x * k) * g)
    rw [Unitary.toUnits.map_mul, mul_assoc]
  · rw [hz₂]
    have hInt := norm_integral_le_of_norm_le_const (μ := μ) (C :=
      A * Langlands.Archimedean.unitHeight (A := M n) g ^ d * (‖b‖ * ‖ε n R (f v)‖) * ‖compactFiniteProfile ds w‖)
      (f := fun k : U n => F a k • R (Unitary.toUnits k * g) (ε n R (f (b • v))))
      (Filter.Eventually.of_forall fun k => by
        have hk : ‖R (Unitary.toUnits k * g)‖ ≤ A * Langlands.Archimedean.unitHeight (A := M n) g ^ d := calc
          _ ≤ C * Langlands.Archimedean.unitHeight (A := M n) (Unitary.toUnits k * g) ^ d := hCd _
          _ ≤ C * (B * Langlands.Archimedean.unitHeight (A := M n) g) ^ d := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (zero_le_one.trans (Langlands.Archimedean.one_le_unitHeight _)) ?_ _) hC
            exact (Langlands.Archimedean.unitHeight_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (hK k) (zero_le_one.trans (Langlands.Archimedean.one_le_unitHeight g)))
          _ = _ := by rw [mul_pow]; dsimp [A]; ring
        rw [norm_smul, map_smul f, map_smul (ε n R), map_smul (R (Unitary.toUnits k * g)), norm_smul]
        have hY : ‖R (Unitary.toUnits k * g) (ε n R (f v))‖ ≤
            (A * Langlands.Archimedean.unitHeight (A := M n) g ^ d) * ‖ε n R (f v)‖ :=
          ((R _).le_opNorm _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
        have hFnorm : ‖F a k‖ ≤ ‖compactFiniteProfile ds w‖ := by
          rw [hFa]
          exact (compactFiniteProfile ds w).norm_coe_le_norm _
        calc
          _ ≤ ‖compactFiniteProfile ds w‖ * (‖b‖ * ((A * Langlands.Archimedean.unitHeight (A := M n) g ^ d) *
                ‖ε n R (f v)‖)) := by gcongr
          _ = _ := by ring)
    simpa only [probReal_univ, mul_one] using hInt

end Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac
