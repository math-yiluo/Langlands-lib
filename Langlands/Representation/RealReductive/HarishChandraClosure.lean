import Langlands.Representation.RealReductive.KFiniteAnalytic
import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Analysis.ComplexSubmoduleClosure
import Mathlib.Analysis.Analytic.Order

/-! # Closures of `(𝔤_ℂ, K)`-submodules of the Harish-Chandra module are `G`-invariant -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FrechetRepresentation.isScalarTower_real

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {π : FrechetRepresentation.{v, w} G}
  {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}

/-- Let `(ρ, dπ)` be a Harish-Chandra module structure on the Harish-Chandra space of `π` (its
smooth `K`-finite vectors) (`IsHarishChandraModuleOf`). For `v` in the Harish-Chandra space, a
continuous complex-linear functional `F` and `X ∈ 𝔤`, the derivative of `t ↦ F (π(exp (t • X)) v)`
is `t ↦ F (π(exp (t • X)) dπ(X) v)`. -/
theorem hasDerivAt_matrixCoeff_exp (hHC : IsHarishChandraModuleOf R π ρ dπ)
    (F : π.Space →L[ℂ] ℂ) (X : R.lieAlgebra) (v : harishChandraSpace R π) (t : ℝ) :
    HasDerivAt (fun t : ℝ => F (π.action (R.exp (t • X)) (v : π.Space)))
      (F (π.action (R.exp (t • X)) (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) v : π.Space))) t := by
  have h := RealReductiveGroup.hasLieDerivativeFrechet_dπ hHC X v
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let L : π.Space →L[ℂ] ℂ := F.comp (π.action (R.exp (t • X)))
  have hL := ((L.restrictScalars ℝ).continuous.tendsto _).comp h
  refine hL.congr fun s => ?_
  have hmul : π.action (R.exp (t • X)) (π.action (R.exp (s • X)) (v : π.Space)) =
      π.action (R.exp ((t + s) • X)) (v : π.Space) := by
    rw [R.exp_add_smul, map_mul]
    rfl
  rw [Function.comp_apply, map_smul, map_sub, ContinuousLinearMap.coe_restrictScalars']
  simp only [L, ContinuousLinearMap.comp_apply, hmul]

/-- **Matrix coefficients vanishing on a `(𝔤_ℂ, K)`-submodule vanish along one-parameter
subgroups.** Let `π` be admissible and `(ρ, dπ)` a Harish-Chandra module structure on its
Harish-Chandra space (the smooth `K`-finite vectors). If a continuous complex-linear functional `F`
vanishes on a `dπ`-stable subspace `U` of the Harish-Chandra space, then `F (π(exp (t • X)) u) = 0`
for `u ∈ U`, `X ∈ 𝔤` and `t ∈ ℝ`: the function is real analytic on `ℝ` and all its derivatives at
`0` are `F (dπ(X)ⁿ u) = 0`. -/
theorem matrixCoeff_exp_eq_zero (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hHC : IsHarishChandraModuleOf R π ρ dπ) {U : Submodule ℂ (harishChandraSpace R π)}
    (hUd : ∀ (X : R.complexLieAlgebra), ∀ x ∈ U, dπ X x ∈ U) (F : π.Space →L[ℂ] ℂ)
    (hF : ∀ x ∈ U, F (x : π.Space) = 0) (X : R.lieAlgebra) {u : harishChandraSpace R π}
    (hu : u ∈ U) (t : ℝ) : F (π.action (R.exp (t • X)) (u : π.Space)) = 0 := by
  set D := dπ ((1 : ℂ) ⊗ₜ[ℝ] X)
  let φ : harishChandraSpace R π → ℝ → ℂ := fun v t => F (π.action (R.exp (t • X)) (v : π.Space))
  have hderiv : ∀ v, deriv (φ v) = φ (D v) := fun v =>
    funext fun t => (hasDerivAt_matrixCoeff_exp hHC F X v t).deriv
  have hiter : ∀ (n : ℕ) (v : harishChandraSpace R π), iteratedDeriv n (φ v) = φ ((D ^ n) v) := by
    intro n
    induction n with
    | zero =>
      intro v
      rw [iteratedDeriv_zero, pow_zero, Module.End.one_apply]
    | succ n ih =>
      intro v
      rw [iteratedDeriv_succ', hderiv, ih, pow_succ, Module.End.mul_apply]
  have hmem : ∀ n : ℕ, (D ^ n) u ∈ U := by
    intro n
    induction n with
    | zero => rwa [pow_zero, Module.End.one_apply]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hUd _ _ ih
  have hanal : ∀ (v : harishChandraSpace R π) (t₀ : ℝ), AnalyticAt ℝ (φ v) t₀ := by
    intro v t₀
    have h := RealReductiveGroup.analyticAt_matrixCoeff_exp hadm hHC
      (F.comp (π.action (R.exp (t₀ • X)))) v X
    have heq : φ v = (fun s : ℝ => (F.comp (π.action (R.exp (t₀ • X))))
        (π.action (R.exp (s • X)) (v : π.Space))) ∘ fun t => t - t₀ := by
      funext t
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, φ]
      congr 1
      show _ = (π.action (R.exp (t₀ • X)) * π.action (R.exp ((t - t₀) • X))) (v : π.Space)
      rw [← map_mul, ← R.exp_add_smul, add_sub_cancel]
    rw [heq]
    exact AnalyticAt.comp_of_eq h (analyticAt_id.sub analyticAt_const) (sub_self t₀)
  have hzero : ∀ n : ℕ, iteratedDeriv n (φ u) 0 = 0 := by
    intro n
    rw [hiter]
    show F (π.action (R.exp ((0 : ℝ) • X)) ((D ^ n) u : π.Space)) = 0
    rw [zero_smul, R.exp_zero, map_one, one_apply_eq_self]
    exact hF _ (hmem n)
  have htop : analyticOrderAt (φ u) 0 = ⊤ := ENat.eq_top_iff_forall_ge.2 fun n =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hanal u 0)).2 fun i _ => hzero i
  exact congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 (hanal u)).1 htop) t

/-- **The closure of a `(𝔤_ℂ, K)`-submodule is `G`-invariant** (Knapp 1986, Theorem 8.9, printed p.
212). Let `π` be admissible and `(ρ, dπ)` a Harish-Chandra module structure on its Harish-Chandra
space (the smooth `K`-finite vectors). If a subspace `U` of the Harish-Chandra space is stable under
every `ρ k` and every `dπ X`, then the closure in `π.Space` of its image is stable under every `π
g`. -/
theorem topologicalClosure_map_invariant (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hHC : IsHarishChandraModuleOf R π ρ dπ) (U : Submodule ℂ (harishChandraSpace R π))
    (hUK : ∀ (k : R.maximalCompact), ∀ x ∈ U, ρ k x ∈ U)
    (hUd : ∀ (X : R.complexLieAlgebra), ∀ x ∈ U, dπ X x ∈ U) :
    ∀ (g : G), ∀ w ∈ (U.map (harishChandraSpace R π).subtype).topologicalClosure,
      π.action g w ∈ (U.map (harishChandraSpace R π).subtype).topologicalClosure := by
  intro g w hw
  set U' := U.map (harishChandraSpace R π).subtype
  have hsurj : Function.Surjective R.cartanMap := by
    obtain ⟨⟨Φ, hΦ⟩, -⟩ := cartanDecomposition 𝔸 G R
    rw [← hΦ]
    exact Φ.surjective
  obtain ⟨⟨k, X⟩, rfl⟩ := hsurj g
  apply Langlands.Analysis.mem_topologicalClosure_of_forall_complex_annihilator
  intro ℓ hℓ
  let ℓ' : π.Space →L[ℂ] ℂ := ℓ.comp (π.action (k : G))
  have hℓ' : ∀ x ∈ U, ℓ' (x : π.Space) = 0 := fun x hx => by
    show ℓ (π.action (k : G) x) = 0
    rw [← hHC.1 k x]
    exact hℓ _ (Submodule.mem_map_of_mem (hUK k x hx))
  let L : π.Space →L[ℂ] ℂ := ℓ'.comp (π.action (R.exp (X : R.lieAlgebra)))
  have hLU : U' ≤ LinearMap.ker (L : π.Space →ₗ[ℂ] ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    have h := matrixCoeff_exp_eq_zero hadm hHC hUd ℓ' hℓ' (X : R.lieAlgebra) hx 1
    rw [one_smul] at h
    exact h
  have hle := Submodule.topologicalClosure_minimal U' hLU L.isClosed_ker
  have h := hle hw
  rw [LinearMap.mem_ker] at h
  show ℓ (π.action (R.cartanMap (k, X)) w) = 0
  rw [R.cartanMap_apply, map_mul]
  exact h

end Langlands.RealReductive
