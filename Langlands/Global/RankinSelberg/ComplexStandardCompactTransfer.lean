import Langlands.Global.RankinSelberg.ComplexCompactDiracTransfer
import Langlands.Global.RankinSelberg.ComplexStandardOrbitClosure
import Langlands.Representation.Archimedean.AdmissibleCompactFiniteClosure
import Langlands.Representation.Archimedean.GKModuleQuotient
import Langlands.Representation.Archimedean.PrincipalSeriesAdmissible
import Langlands.Representation.Archimedean.SmoothIntertwiner
import Langlands.Representation.Archimedean.SmoothKFiniteAdmissibility
import Langlands.Representation.Archimedean.UnitaryCompactAdmissibility

/-! # Weighted compact transfer for the complex standard module -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator TensorProduct
open scoped Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac
open scoped Langlands.Archimedean.ComplexDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open DerivativeSmoothVectors

universe uE uE₁ uE₂

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {ds : List ComplexCharacterData}

local notation "G" n:max => Langlands.GeneralLinear n ℂ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "K" n:max => unitaryCompact ℂ n
local notation "M" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "I" n:max => matrixModel ℂ n
local notation "V" n:max ds:max => Automorphic.complexStandardKFinite n ds
local notation "D" n:max R:max => DerivativeSmoothVectors (I n) R
local notation:max "ε" n:max R:max => derivativeCLM (I n) R []

private def compactEquiv (n : ℕ) : U n ≃ₜ* K n where
  toFun := matrixUnitaryToCompact ℂ n
  invFun := unitaryCompactMatrix ℂ n
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' := (matrixUnitaryToCompact ℂ n).map_mul
  continuous_toFun := continuous_matrixUnitaryToCompact ℂ n
  continuous_invFun := continuous_unitaryCompactMatrix ℂ n

private theorem weightedOrbit_lift
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : G n →* (E →L[ℂ] E)) (hR : IsContinuousRepresentation R)
    (p : V n ds →ₗ[ℂ] D n R)
    (hp : IsSmoothGKIntertwiner ℂ n R (complexStandardRep n ds) (complexStandardLie n ds) p)
    {d : ℕ} (τ : U n →* M d) (F : (Fin d → ℂ) →ₗ[ℂ] C(U n, ℂ))
    (hF : ∀ (k x : U n) (a : Fin d → ℂ), F (τ k *ᵥ a) x = F a (k⁻¹ * x))
    (a : Fin d → ℂ) (g : G n) (v : V n ds) :
    ∃ z : V n ds, ε n R (p z) =
      ∫ k : U n, F a k • R (Unitary.toUnits k * g) (ε n R (p v)) ∂Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n := by
  let c := compactEquiv n
  let ν := (Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n).map c
  let : ν.IsHaarMeasure := Measure.isHaarMeasure_map_of_isFiniteMeasure _
    c.toMonoidHom c.continuous c.surjective
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure ((Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n).map c))
  let ρ := complexStandardRep n ds
  let σ : Representation ℂ (K n) (V n ds) := ρ.comp c.symm.toMonoidHom
  let P := (ε n R).toLinearMap.comp p
  let C := complexStandardUnderlyingRange R p
  have hC (h : G n) {x : E} (hx : x ∈ C) : R h x ∈ C :=
    complexStandard_rangeClosure_invariant R p hp.2 h hx
  have hP (k : K n) (x : V n ds) : P (σ k x) = normCompactRepresentation (K n) R k (P x) := by
    have hk : Unitary.toUnits (c.symm k) = (k : G n) :=
      congrArg Subtype.val (c.apply_symm_apply k)
    exact congrArg (ε n R) ((hp.1 (c.symm k) x).trans (by rw [hk]))
  let W : Subrepresentation (normCompactRepresentation (K n) R) :=
    { toSubmodule := P.range
      apply_mem_toSubmodule := by
        rintro k _ ⟨x, rfl⟩
        exact ⟨σ k x, hP k x⟩ }
  have hGK := isComplexGKModule_complexStandardModule n ds
  have hfin (x : V n ds) : FiniteVectors.IsFiniteVector σ x := by
    let : FiniteDimensional ℂ (FiniteVectors.orbitSpan ρ x) := hGK.1 x
    apply Submodule.finiteDimensional_of_le (S₂ := FiniteVectors.orbitSpan ρ x)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact FiniteVectors.action_mem_orbitSpan ρ (c.symm k) x
  have hcont (x : V n ds) (ℓ : V n ds →ₗ[ℂ] ℂ) : Continuous (fun k : K n => ℓ (σ k x)) :=
    (hGK.2.1 x ℓ).comp c.symm.continuous
  have hadmσ : IsAdmissibleGKModule σ := by
    intro l η hη
    let η' := η.comp c.toMonoidHom
    have hEq : gkIntertwiners σ l η = gkIntertwiners ρ l η' := by
      ext T
      constructor
      · intro hT k x
        have h := hT (c k) x
        change T (η (c k) *ᵥ x) = ρ (c.symm (c k)) (T x) at h
        rwa [c.symm_apply_apply] at h
      · intro hT k x
        have h := hT (c.symm k) x
        change T (η (c (c.symm k)) *ᵥ x) = ρ (c.symm k) (T x) at h
        rwa [c.apply_symm_apply] at h
    rw [hEq]
    exact PrincipalSeries.isAdmissibleGKModule_principalSeriesRep ℂ n
      (complexPositionCharacter ds) l η' (hη.comp c.continuous)
  let T : σ.IntertwiningMap (normCompactRepresentation (K n) R) :=
    P.intertwiningMap_of_isIntertwiningMap _ _ hP
  let A : σ.IntertwiningMap W.toRepresentation :=
    (P.codRestrict W.toSubmodule (fun x => ⟨x, rfl⟩)).intertwiningMap_of_isIntertwiningMap _ _
      (fun k x => Subtype.ext (hP k x))
  have hA : Function.Surjective A := by
    intro y
    obtain ⟨x, hx⟩ := y.prop
    exact ⟨x, Subtype.ext hx⟩
  have hW : ∀ x ∈ W.toSubmodule, FiniteVectors.IsFiniteVector (normCompactRepresentation (K n) R) x := by
    rintro _ ⟨x, rfl⟩
    exact (hfin x).map T
  let τ' := τ.comp c.symm.toMonoidHom
  let F' := (ContinuousMap.compCLM ℂ ℂ (⟨c.symm, c.symm.continuous⟩ : C(K n, U n))).toLinearMap.comp F
  have hF' (k x : K n) (u : Fin d → ℂ) : F' (τ' k *ᵥ u) x = F' u (k⁻¹ * x) := by
    change F (τ (c.symm k) *ᵥ u) (c.symm x) = F u (c.symm (k⁻¹ * x))
    rw [map_mul, map_inv, hF]
  let j : C(K n, G n) := ⟨Subtype.val, continuous_subtype_val⟩
  let q := compactWeightedOrbit ν R hR j (F' a) (R g (P v))
  have hqfin : FiniteVectors.IsFiniteVector (normCompactRepresentation (K n) R) q :=
    isFiniteVector_compactWeightedOrbit (K n) ν R hR τ' F' hF' a (R g (P v))
  let b (k : K n) : E := F' a k • R (k : G n) (R g (P v))
  have hb : Integrable b ν := integrable_compactWeightedOrbit ν R hR j (F' a) _
  have hg : R g (P v) ∈ C := hC g (Submodule.le_topologicalClosure P.range ⟨v, rfl⟩)
  have hqC : q ∈ W.toSubmodule.topologicalClosure := by
    let : IsClosed (C : Set E) := Submodule.isClosed_topologicalClosure _
    apply (Submodule.Quotient.mk_eq_zero C).mp
    change C.mkQL (∫ k : K n, b k ∂ν) = 0
    rw [← C.mkQL.integral_comp_comm hb]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun k =>
      (Submodule.Quotient.mk_eq_zero C).mpr (C.smul_mem (F' a k) (hC _ hg)))
  obtain ⟨z, hz⟩ := admissibleCompactFiniteClosure (K n) ν R W hR
    (hadmσ.of_surjective hfin hcont A hA) hW hqC hqfin
  refine ⟨z, ?_⟩
  change P z = _
  rw [hz]
  change (∫ k, b k ∂(Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n).map c.toHomeomorph.toMeasurableEquiv) = _
  rw [integral_map_equiv (μ := Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n) c.toHomeomorph.toMeasurableEquiv b]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k => ?_
  change F a (c.symm (c k)) • R (Unitary.toUnits k) (R g (P v)) =
    F a k • R (Unitary.toUnits k * g) (P v)
  rw [c.symm_apply_apply, map_mul, mul_apply_eq_comp]

section Product

variable {E₁ : Type uE₁} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  {E₂ : Type uE₂} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  (R₁ : G n →* (E₁ →L[ℂ] E₁)) (R₂ : G n →* (E₂ →L[ℂ] E₂))

private def productAction : G n →* ((E₁ × E₂) →L[ℂ] (E₁ × E₂)) where
  toFun g := (R₁ g).prodMap (R₂ g)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro v
    change (R₁ (1 : G n) v.1, R₂ (1 : G n) v.2) = v
    simp only [map_one, one_apply_eq_self]
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [map_mul, mul_apply_eq_comp, ContinuousLinearMap.coe_prodMap', Prod.map]

local notation "R₁₂" => productAction R₁ R₂

private theorem smoothPair (v₁ : D n R₁) (v₂ : D n R₂) :
    ContMDiff (I n) 𝓘(ℝ, E₁ × E₂) ∞ (orbitMap R₁₂ (ε n R₁ v₁, ε n R₂ v₂)) :=
  (toSmooth (I n) R₁ v₁).prop.prodMk_space (toSmooth (I n) R₂ v₂).prop

private def pairVector (v₁ : D n R₁) (v₂ : D n R₂) : D n R₁₂ :=
  (toSmooth (I n) R₁₂).symm ⟨(ε n R₁ v₁, ε n R₂ v₂), smoothPair R₁ R₂ v₁ v₂⟩

private theorem pairVector_operator (X : M n) (v₁ : D n R₁) (v₂ : D n R₂) :
    operator (I n) R₁₂ X (pairVector R₁ R₂ v₁ v₂) =
      pairVector R₁ R₂ (operator (I n) R₁ X v₁) (operator (I n) R₂ X v₂) := by
  apply (toSmooth (I n) R₁₂).injective
  apply Subtype.ext
  apply Prod.ext
  · exact (SmoothIntertwiner.lieDerivative_map (I n) R₁₂ R₁
      (ContinuousLinearMap.fst ℂ E₁ E₂) (fun _ _ => rfl) X (smoothPair R₁ R₂ v₁ v₂)).symm
  · exact (SmoothIntertwiner.lieDerivative_map (I n) R₁₂ R₂
      (ContinuousLinearMap.snd ℂ E₁ E₂) (fun _ _ => rfl) X (smoothPair R₁ R₂ v₁ v₂)).symm

private theorem underlying_pairVector (v₁ : D n R₁) (v₂ : D n R₂) :
    ε n R₁₂ (pairVector R₁ R₂ v₁ v₂) = (ε n R₁ v₁, ε n R₂ v₂) := rfl

private def pairMap (e : V n ds →ₗ[ℂ] D n R₁) (f : V n ds →ₗ[ℂ] D n R₂) :
    V n ds →ₗ[ℂ] D n R₁₂ where
  toFun x := pairVector R₁ R₂ (e x) (f x)
  map_add' x y := by
    apply (toSmooth (I n) R₁₂).injective
    apply Subtype.ext
    change ε n R₁₂ (pairVector R₁ R₂ (e (x + y)) (f (x + y))) =
      ε n R₁₂ (pairVector R₁ R₂ (e x) (f x) + pairVector R₁ R₂ (e y) (f y))
    simp only [map_add, underlying_pairVector, Prod.mk_add_mk]
  map_smul' c x := by
    apply (toSmooth (I n) R₁₂).injective
    apply Subtype.ext
    change ε n R₁₂ (pairVector R₁ R₂ (e (c • x)) (f (c • x))) =
      ε n R₁₂ (c • pairVector R₁ R₂ (e x) (f x))
    simp only [map_smul, underlying_pairVector, Prod.smul_mk]

end Product

/-- A compact weighted average in the product of two smooth realizations of the
standard module belongs to their common algebraic image. -/
def ComplexStandardCompactTransferStatement : Prop :=
  ∀ (n : ℕ) (ds : List ComplexCharacterData)
    (E₁ : Type uE₁) [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    (R₁ : G n →* (E₁ →L[ℂ] E₁)) (e : V n ds →ₗ[ℂ] D n R₁)
    (E₂ : Type uE₂) [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    (R₂ : G n →* (E₂ →L[ℂ] E₂)) (f : V n ds →ₗ[ℂ] D n R₂),
    IsContinuousRepresentation R₁ → IsContinuousRepresentation R₂ →
    IsSmoothGKIntertwiner ℂ n R₁ (complexStandardRep n ds) (complexStandardLie n ds) e →
    IsSmoothGKIntertwiner ℂ n R₂ (complexStandardRep n ds) (complexStandardLie n ds) f →
    ∀ (d : ℕ) (τ : U n →* M d) (F : (Fin d → ℂ) →ₗ[ℂ] C(U n, ℂ)),
      (∀ (k x : U n) (a : Fin d → ℂ), F (τ k *ᵥ a) x = F a (k⁻¹ * x)) →
      ∀ (a : Fin d → ℂ) (g : G n) (v : V n ds), ∃ z : V n ds,
        ε n R₁ (e z) = ∫ k : U n, F a k • R₁ (Unitary.toUnits k * g) (ε n R₁ (e v)) ∂Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n ∧
        ε n R₂ (f z) = ∫ k : U n, F a k • R₂ (Unitary.toUnits k * g) (ε n R₂ (f v)) ∂Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n

set_option maxHeartbeats 800000 in
theorem complexStandardCompactTransfer : ComplexStandardCompactTransferStatement.{uE₁, uE₂} := by
  intro n ds E₁ _ _ _ R₁ e E₂ _ _ _ R₂ f hR₁ hR₂ he hf d τ F hF a g v
  let R := productAction R₁ R₂
  have hR : IsContinuousRepresentation R :=
    (hR₁.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (hR₂.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  let p := pairMap R₁ R₂ e f
  have hp : IsSmoothGKIntertwiner ℂ n R (complexStandardRep n ds) (complexStandardLie n ds) p := by
    constructor
    · intro k w
      apply (toSmooth (I n) R).injective
      apply Subtype.ext
      change (ε n R₁ (e (complexStandardRep n ds k w)), ε n R₂ (f (complexStandardRep n ds k w))) =
        (R₁ (Unitary.toUnits k) (ε n R₁ (e w)), R₂ (Unitary.toUnits k) (ε n R₂ (f w)))
      rw [he.1, hf.1]
      rfl
    · intro X w
      change pairVector R₁ R₂ (e (complexStandardLie n ds (1 ⊗ₜ[ℝ] X) w))
        (f (complexStandardLie n ds (1 ⊗ₜ[ℝ] X) w)) =
        operator (I n) R X (pairVector R₁ R₂ (e w) (f w))
      rw [he.2, hf.2, pairVector_operator]
  obtain ⟨z, hz⟩ := weightedOrbit_lift R hR p hp τ F hF a g v
  let j : C(U n, G n) := ⟨fun k => Unitary.toUnits k * g,
    continuous_unitary_toUnits.mul continuous_const⟩
  have hi : Integrable (fun k : U n => F a k • R (Unitary.toUnits k * g) (ε n R (p v))) (Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n) :=
    integrable_compactWeightedOrbit (Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n) R hR j (F a) (ε n R (p v))
  have h₁ := congrArg (ContinuousLinearMap.fst ℂ E₁ E₂) hz
  have h₂ := congrArg (ContinuousLinearMap.snd ℂ E₁ E₂) hz
  rw [← (ContinuousLinearMap.fst ℂ E₁ E₂).integral_comp_comm hi] at h₁
  rw [← (ContinuousLinearMap.snd ℂ E₁ E₂).integral_comp_comm hi] at h₂
  exact ⟨z, h₁, h₂⟩

end Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac
