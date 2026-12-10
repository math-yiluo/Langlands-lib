import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientProof
import Langlands.Representation.RealReductive.KFiniteAnalytic
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-!
# Coefficient equality from a common Harish-Chandra quotient

Continuous linear functionals agreeing on Harish-Chandra vectors with the same
image in a common module give equal coefficients at all group elements.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w₁ w₂ w₃

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Compatible continuous linear functionals give the same coefficient for
Harish-Chandra vectors with equal image under two intertwiners to a common module. -/
def CommonQuotientCoefficientEqualityStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (V₁ : FrechetRepresentation.{v, w₁} G) (V₂ : FrechetRepresentation.{v, w₂} G)
    (ρ₁ : Representation ℂ R.maximalCompact (harishChandraSpace R V₁))
    (d₁ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V₁))
    (h₁ : IsHarishChandraModuleOf R V₁ ρ₁ d₁)
    (ρ₂ : Representation ℂ R.maximalCompact (harishChandraSpace R V₂))
    (d₂ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V₂))
    (h₂ : IsHarishChandraModuleOf R V₂ ρ₂ d₂),
    let X₁ := GKModule.ofRepresentation V₁ ρ₁ d₁ h₁
    let X₂ := GKModule.ofRepresentation V₂ ρ₂ d₂ h₂
    ∀ (Y : GKModule.{u, v, w₃} R)
      (q₁ : X₁.Space →ₗ[ℂ] Y.Space) (q₂ : X₂.Space →ₗ[ℂ] Y.Space),
      X₁.IsIntertwiner Y q₁ → X₂.IsIntertwiner Y q₂ →
      IsAdmissibleLC V₁.action R.maximalCompact → IsAdmissibleLC V₂.action R.maximalCompact →
      ∀ (ℓ₁ : V₁.Space →L[ℂ] ℂ) (ℓ₂ : V₂.Space →L[ℂ] ℂ),
        (∀ (x₁ : harishChandraSpace R V₁) (x₂ : harishChandraSpace R V₂),
          q₁ x₁ = q₂ x₂ → ℓ₁ x₁.val = ℓ₂ x₂.val) →
        ∀ (x₁ : harishChandraSpace R V₁) (x₂ : harishChandraSpace R V₂),
          q₁ x₁ = q₂ x₂ → ∀ g : G, ℓ₁ (V₁.action g x₁.val) = ℓ₂ (V₂.action g x₂.val)

open RealReductiveGroup in
private theorem analyticAt_compact_exp_coefficient
    {V : FrechetRepresentation.{v, w₁} G}
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V)}
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V)}
    (hHC : IsHarishChandraModuleOf R V ρ d) (hadm : IsAdmissibleLC V.action R.maximalCompact)
    (ℓ : V.Space →L[ℂ] ℂ) (k : G) (Z : R.lieAlgebra) (x : harishChandraSpace R V) (t₀ : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => ℓ (V.action (k * R.exp (t • Z)) x.val)) t₀ := by
  let F := ℓ.comp (V.action (k * R.exp (t₀ • Z)))
  have h := analyticAt_matrixCoeff_exp hadm hHC F x Z
  have heq : (fun t : ℝ => ℓ (V.action (k * R.exp (t • Z)) x.val)) =
      (fun s : ℝ => F (V.action (R.exp (s • Z)) x.val)) ∘ fun t => t - t₀ := by
    funext t
    simp only [Function.comp_apply, F, ContinuousLinearMap.comp_apply]
    congr 1
    change _ = (V.action (k * R.exp (t₀ • Z)) * V.action (R.exp ((t - t₀) • Z))) x.val
    rw [← map_mul, mul_assoc, ← R.exp_add_smul, add_sub_cancel]
  rw [heq]
  exact AnalyticAt.comp_of_eq h (analyticAt_id.sub analyticAt_const) (sub_self t₀)

open RealReductiveGroup in
/-- Equality on the Harish-Chandra fibre product determines the two group coefficients. -/
theorem commonQuotientCoefficientEquality :
    CommonQuotientCoefficientEqualityStatement.{u, v, w₁, w₂, w₃} R := by
  intro V₁ V₂ ρ₁ d₁ h₁ ρ₂ d₂ h₂
  dsimp only
  intro Y q₁ q₂ hq₁ hq₂ hadm₁ hadm₂ ℓ₁ ℓ₂ hℓ x₁ x₂ hx g
  have hcartan : Function.Surjective R.cartanMap := by
    obtain ⟨⟨Φ, hΦ⟩, -⟩ := cartanDecomposition 𝔸 G R
    rw [← hΦ]
    exact Φ.surjective
  obtain ⟨⟨k, Z⟩, rfl⟩ := hcartan g
  let A : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)
  let φ (y₁ : harishChandraSpace R V₁) (y₂ : harishChandraSpace R V₂) (t : ℝ) :=
    ℓ₁ (V₁.action ((k : G) * R.exp (t • (Z : R.lieAlgebra))) y₁.val) -
      ℓ₂ (V₂.action ((k : G) * R.exp (t • (Z : R.lieAlgebra))) y₂.val)
  have hderiv (y₁ : harishChandraSpace R V₁) (y₂ : harishChandraSpace R V₂) :
      deriv (φ y₁ y₂) = φ (d₁ A y₁) (d₂ A y₂) := by
    funext t
    exact ((hasDerivAt_coeff_mul_exp_smul ℓ₁ (k : G)
      (hasLieDerivativeFrechet_dπ h₁ (Z : R.lieAlgebra) y₁) t).sub
      (hasDerivAt_coeff_mul_exp_smul ℓ₂ (k : G)
        (hasLieDerivativeFrechet_dπ h₂ (Z : R.lieAlgebra) y₂) t)).deriv
  have hzero (n : ℕ) (y₁ : harishChandraSpace R V₁) (y₂ : harishChandraSpace R V₂)
      (hy : q₁ y₁ = q₂ y₂) : iteratedDeriv n (φ y₁ y₂) 0 = 0 := by
    induction n generalizing y₁ y₂ with
    | zero =>
      simp only [iteratedDeriv_zero, φ, zero_smul, R.exp_zero, mul_one, sub_eq_zero]
      rw [← h₁.1 k y₁, ← h₂.1 k y₂]
      apply hℓ
      exact (hq₁.1 k y₁).trans ((congrArg (Y.compactAction k) hy).trans (hq₂.1 k y₂).symm)
    | succ n ih =>
      rw [iteratedDeriv_succ', hderiv]
      apply ih
      exact (hq₁.2 A y₁).trans ((congrArg (Y.lieAction A) hy).trans (hq₂.2 A y₂).symm)
  have hanal (t : ℝ) : AnalyticAt ℝ (φ x₁ x₂) t :=
    (analyticAt_compact_exp_coefficient h₁ hadm₁ ℓ₁ (k : G) Z x₁ t).sub
      (analyticAt_compact_exp_coefficient h₂ hadm₂ ℓ₂ (k : G) Z x₂ t)
  have htop : analyticOrderAt (φ x₁ x₂) 0 = ⊤ := ENat.eq_top_iff_forall_ge.2 fun n =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hanal 0)).2 fun i _ =>
      hzero i x₁ x₂ hx
  have hAtOne : φ x₁ x₂ 1 = 0 :=
    congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 hanal).1 htop) 1
  simpa only [φ, one_smul, sub_eq_zero, R.cartanMap_apply] using hAtOne

end Langlands.RealReductive
