import Langlands.Representation.RealReductive.InductionCompactContinuous
import Langlands.Representation.RealReductive.ParabolicEvaluation

/-! # Admissibility of induction from an admissible Levi representation -/

open Langlands.Archimedean Langlands.FiniteVectors MeasureTheory
open scoped Matrix

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- Normalized induction preserves admissibility of the inducing Hilbert
representation, by compact Frobenius evaluation. -/
def NormalizedInductionOfAdmissibleStatement : Prop :=
  ∀ (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    IsAdmissibleLC σ.action P.zeroLevi.maximalCompact →
    IsAdmissibleLC (P.normalizedInduction σ ν).action R.maximalCompact

set_option maxHeartbeats 3000000 in
theorem normalizedInductionOfAdmissible : NormalizedInductionOfAdmissibleStatement.{u, v, w} P := by
  classical
  intro σ ν hadm d τ hτ
  let K := R.maximalCompact
  let V := P.normalizedInductionSpace σ ν
  let π := P.normalizedInductionRep σ ν
  let J := intertwiners π K d τ
  change FiniteDimensional ℂ J
  let A (T : J) (x : Fin d → ℂ) : Lp σ.Space 2 R.maximalCompactHaar :=
    (T.val x : V).val
  have hRep (T : J) (x : Fin d → ℂ) : ∃ ψ : C(K, σ.Space),
      ContinuousMap.toLp 2 R.maximalCompactHaar ℂ ψ = A T x ∧ P.IsCompactCovariant σ ψ := by
    let ρ := (linearRepresentation π).comp R.maximalCompact.subtype
    have hle : orbitSpan ρ (T.val x) ≤ LinearMap.range T.val := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨τ k *ᵥ x, T.property k x⟩
    have hfin : IsFiniteVector ρ (T.val x) :=
      FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    exact P.exists_continuousMap_toLp_of_compactFinite σ ν (T.val x) hfin
  choose ψ hψ hcov using hRep
  let I : C(K, σ.Space) →L[ℂ] Lp σ.Space 2 R.maximalCompactHaar :=
    ContinuousMap.toLp 2 R.maximalCompactHaar ℂ
  have hI : Function.Injective I := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) R.maximalCompactHaar
  have hIψ (T : J) (x : Fin d → ℂ) : I (ψ T x) = A T x := hψ T x
  have hleft (T : J) (k : K) (x : Fin d → ℂ) (l : K) :
      ψ T (τ k *ᵥ x) l = ψ T x (k⁻¹ * l) := by
    have hco (a : Fin d → ℂ) : A T a =ᵐ[R.maximalCompactHaar] ψ T a := by
      rw [← hψ T a]
      exact ContinuousMap.coeFn_toLp (p := 2) (μ := R.maximalCompactHaar) (𝕜 := ℂ) (ψ T a)
    have hAct : A T (τ k *ᵥ x) =ᵐ[R.maximalCompactHaar]
        fun l => A T x (k⁻¹ * l) := by
      change ((T.val (τ k *ᵥ x) : V) : Lp σ.Space 2 R.maximalCompactHaar) =ᵐ[_] _
      rw [T.property k x]
      exact P.ae_normalizedInductionRep_compact σ ν k (T.val x)
    have he : ψ T (τ k *ᵥ x) =ᵐ[R.maximalCompactHaar] fun l => ψ T x (k⁻¹ * l) := by
      let m := measurePreserving_mul_left R.maximalCompactHaar k⁻¹
      filter_upwards [hco (τ k *ᵥ x), hAct, m.quasiMeasurePreserving.ae (hco x)] with j h₁ h₂ h₃
      exact h₁.symm.trans (h₂.trans h₃)
    exact congrFun (Measure.eq_of_ae_eq he (ψ T (τ k *ᵥ x)).continuous
      ((ψ T x).continuous.comp (continuous_const.mul continuous_id))) l
  let F : J →ₗ[ℂ] (Fin d → ℂ) →ₗ[ℂ] C(K, σ.Space) :=
    LinearMap.mk₂ ℂ ψ
      (fun T U x => hI (by
        rw [map_add I, hIψ, hIψ, hIψ]
        rfl))
      (fun c T x => hI (by
        rw [map_smul I, hIψ, hIψ]
        rfl))
      (fun T x y => hI (by
        rw [map_add I, hIψ, hIψ, hIψ]
        exact congrArg Subtype.val (map_add T.val x y)))
      (fun c T x => hI (by
        rw [map_smul I, hIψ, hIψ]
        exact congrArg Subtype.val (map_smul T.val c x)))
  let ev : C(K, σ.Space) →ₗ[ℂ] σ.Space := (ContinuousMap.evalCLM ℂ (1 : K)).toLinearMap
  let T₁ : J →ₗ[ℂ] ((Fin d → ℂ) →ₗ[ℂ] σ.Space) := (LinearMap.compRight ℂ ev).comp F
  have hEval (T : J) (x : Fin d → ℂ) : T₁ T x = ψ T x 1 := rfl
  let τM := τ.comp P.zeroLeviCompactMap
  let J_M := intertwiners σ.action P.zeroLevi.maximalCompact d τM
  have hτM : Continuous τM :=
    hτ.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  let _ : FiniteDimensional ℂ J_M := hadm d τM hτM
  let T₂ : J →ₗ[ℂ] J_M := T₁.codRestrict _ fun T => by
    intro k x
    let kK := P.zeroLeviCompactMap k
    change T₁ T (τ kK *ᵥ x) = σ.action (k : P.zeroLeviSubgroup) (T₁ T x)
    rw [hEval, hEval, hleft, mul_one]
    have hc := hcov T x 1 ((kK⁻¹ : K) : G) (kK⁻¹).property
      ((k : P.zeroLeviSubgroup)⁻¹).property
    change ψ T x (1 * kK⁻¹) =
      σ.action ((k : P.zeroLeviSubgroup)⁻¹)⁻¹ (ψ T x 1) at hc
    simpa only [one_mul, inv_inv] using hc
  refine FiniteDimensional.of_injective T₂ fun T U he => ?_
  have he' : T₁ T = T₁ U := congrArg Subtype.val he
  have hpoint (T : J) (x : Fin d → ℂ) (k : K) :
      ψ T x k = T₁ T (τ k⁻¹ *ᵥ x) := by
    rw [hEval]
    simpa only [inv_inv, mul_one] using (hleft T k⁻¹ x 1).symm
  have hψeq (x : Fin d → ℂ) : ψ T x = ψ U x := by
    ext k
    exact (hpoint T x k).trans ((congrArg (fun f : (Fin d → ℂ) →ₗ[ℂ] σ.Space =>
      f (τ k⁻¹ *ᵥ x)) he').trans (hpoint U x k).symm)
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (hIψ T x).symm.trans ((congrArg I (hψeq x)).trans (hIψ U x))

end Langlands.RealReductive.ParabolicPair
