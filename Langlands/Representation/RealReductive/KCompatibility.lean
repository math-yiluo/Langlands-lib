import Langlands.Representation.RealReductive.UnitaryCompletion
import Langlands.Representation.RealReductive.ExponentialOneParameterLaw
import Langlands.Representation.RealReductive.Pair

/-!
# Compatibility of the exponential series with the action of `K`

Let `(ρ, π)` be an admissible `(𝔤_ℂ, K)`-module on `V` for a linear real reductive group, `b` a
positive definite `K`-invariant Hermitian form on `V` for which the operators `π(1 ⊗ X)`,
`X ∈ 𝔤`, are skew, and `S` a skew series on the completion `H` of `V` for `b` whose dense map is
the canonical embedding and whose operators are `X ↦ π(1 ⊗ X)` (for instance
`UnitaryCompletion.skewSeries`). This module relates the isometries `S.U Z` to the unitary
representation `kRep b` of `K` on `H`:

* `kRep_U`: `kRep b k ∘ U Z = U (Ad(k) Z) ∘ kRep b k` when `R_S ‖Z‖ < 1` and
  `R_S ‖Ad(k) Z‖ < 1`; this comes from `ρ(k) π(X) = π(Ad(k) X) ρ(k)` termwise in the
  exponential series (`kRep_ser`);
* `U_eq_kRep_exp`: for `W ∈ 𝔨₀` with `R_S ‖W‖ < 1`, `U W = kRep b (exp W)`. Both sides, applied
  to `v ∈ V` along `t ↦ t W`, solve the same linear differential equation
  `D'(t) = D(t) ∘ π(1 ⊗ W)`: for `kRep` because `t ↦ exp (t W)` is a one-parameter subgroup of
  `K` with tangent vector `1 ⊗ W`, along which the `(𝔤, K)`-module axioms differentiate the
  `K`-orbits. Uniqueness for this equation (`OperatorExp.eq_zero_of_hasDerivAt_op`) gives the
  equality.
-/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace TensorProduct Nat

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

namespace Langlands.RealReductive

namespace UnitaryCompletion

open RealReductiveGroup Langlands.Analysis Langlands.Analysis.OperatorExp

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {V : Type w} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ R.maximalCompact V} {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- `ρ(k) π(1 ⊗ Z)ⁿ = π(1 ⊗ Ad(k) Z)ⁿ ρ(k)`. -/
theorem rho_lieOp_pow (hGK : R.IsGKModule ρ π) (k : R.maximalCompact) (Z : R.lieAlgebra)
    (n : ℕ) (v : V) :
    ρ k ((lieOp R π Z ^ n) v) = (lieOp R π (R.maximalCompactAdjoint k Z) ^ n) (ρ k v) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    show ρ k (π ((1 : ℂ) ⊗ₜ[ℝ] Z) ((lieOp R π Z ^ n) v)) = _
    rw [hGK.2.2.2]
    rfl

variable (b : Langlands.InvariantPositiveForm ρ)
  (S : SkewSeries R.lieAlgebra V (FormCompletion.Completion b.toInnerProductCore))

/-- **`K`-equivariance of the exponential series**:
`ρ̄(k) (∑ (n!)⁻¹ π(1 ⊗ Z)ⁿ v) = ∑ (n!)⁻¹ π(1 ⊗ Ad(k) Z)ⁿ ρ(k) v`. -/
theorem kRep_ser (hGK : R.IsGKModule ρ π) (hι : S.ι = FormCompletion.embed b.toInnerProductCore)
    (hop : S.op = lieOp R π) (k : R.maximalCompact) {Z : R.lieAlgebra} (hZ : S.R * ‖Z‖ < 1)
    (hkZ : S.R * ‖R.maximalCompactAdjoint k Z‖ < 1) (v : V) :
    kRep b k (S.ser Z v) = S.ser (R.maximalCompactAdjoint k Z) (ρ k v) := by
  have h := (kRep b k).hasSum (S.hasSum_ser hZ v)
  refine h.unique ?_
  convert S.hasSum_ser hkZ (ρ k v) using 1
  funext n
  rw [ContinuousLinearMap.map_smul_of_tower, hop, ← rho_lieOp_pow hGK, hι]
  simp only [kRep, FormCompletion.extendRep_embed]

/-- **`K`-equivariance of the isometries**: `ρ̄(k) ∘ U Z = U (Ad(k) Z) ∘ ρ̄(k)`. -/
theorem kRep_U (hGK : R.IsGKModule ρ π) (hι : S.ι = FormCompletion.embed b.toInnerProductCore)
    (hop : S.op = lieOp R π) (k : R.maximalCompact) {Z : R.lieAlgebra} (hZ : S.R * ‖Z‖ < 1)
    (hkZ : S.R * ‖R.maximalCompactAdjoint k Z‖ < 1)
    (x : FormCompletion.Completion b.toInnerProductCore) :
    kRep b k (S.U Z x) = S.U (R.maximalCompactAdjoint k Z) (kRep b k x) := by
  refine S.ext_ι (f := fun x => kRep b k (S.U Z x))
    (g := fun x => S.U (R.maximalCompactAdjoint k Z) (kRep b k x))
    ((kRep b k).continuous.comp (S.U Z).continuous)
    ((S.U _).continuous.comp (kRep b k).continuous) (fun v => ?_) x
  have e : kRep b k (S.ι v) = S.ι (ρ k v) := by
    rw [hι]
    simp only [kRep, FormCompletion.extendRep_embed]
  rw [S.U_ι hZ, kRep_ser b S hGK hι hop k hZ hkZ, e, S.U_ι hkZ]

/-- **The isometries of `𝔨₀` are the operators of `K`**: for `W ∈ 𝔨₀ = R.realKAlgebra` with
`R_S ‖W‖ < 1`, `U W = ρ̄(exp W)`. -/
theorem U_eq_kRep_exp (hGK : R.IsGKModule ρ π)
    (hι : S.ι = FormCompletion.embed b.toInnerProductCore) (hop : S.op = lieOp R π)
    {W : R.lieAlgebra} (hW : W ∈ R.realKAlgebra) (hRW : S.R * ‖W‖ < 1)
    (x : FormCompletion.Completion b.toInnerProductCore) :
    S.U W x = kRep b ⟨R.exp W, R.exp_mem_maximalCompact hW⟩ x := by
  set γ := R.maximalCompactOneParameter hW with hγdef
  have hγ : ∀ a c : ℝ, γ (a + c) = γ a * γ c := fun a c => Subtype.ext (R.exp_add_smul W a c)
  have hγ0 : γ 0 = 1 := (R.isPairTangent_maximalCompactOneParameter hW).1
  have hd : ∀ (t : ℝ) (u : V) (ℓ : V →ₗ[ℂ] ℂ), HasDerivAt (fun s => ℓ (ρ (γ s) u))
      (ℓ (ρ (γ t) (π ((1 : ℂ) ⊗ₜ[ℝ] W) u))) t := by
    intro t u ℓ
    have h0 := hGK.2.2.1 γ ((1 : ℂ) ⊗ₜ[ℝ] W) (R.isPairTangent_maximalCompactOneParameter hW) u
      (ℓ ∘ₗ ρ (γ t))
    have h0' : HasDerivAt (fun h => (ℓ ∘ₗ ρ (γ t)) (ρ (γ h) u))
        ((ℓ ∘ₗ ρ (γ t)) (π ((1 : ℂ) ⊗ₜ[ℝ] W) u)) (t - t) := by
      rwa [sub_self]
    refine (h0'.comp_sub_const t t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [LinearMap.comp_apply]
    rw [← Module.End.mul_apply, ← map_mul, ← hγ, show t + (s - t) = s by ring]
  have hdH : ∀ (t : ℝ) (u : V), HasDerivAt (fun s => S.ι (ρ (γ s) u))
      (S.ι (ρ (γ t) (S.op W u))) t := by
    intro t u
    rw [hop]
    exact FormCompletion.hasDerivAt_orbit_of_isFiniteVector S.ι (hGK.1 u) γ (hd t u)
  have hRW1 : S.R * ‖W‖ * 1 < 1 := by rwa [mul_one]
  have hsW : ∀ s ∈ Set.Icc (0 : ℝ) 1, S.R * ‖s • W‖ < 1 := fun s hs =>
    S.norm_smul_lt hRW1 (by rw [abs_of_nonneg hs.1]; exact hs.2)
  let D : ℝ → V → FormCompletion.Completion b.toInnerProductCore :=
    fun s u => S.ι (ρ (γ s) u) - S.U (s • W) (S.ι u)
  have hD : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u,
      HasDerivAt (fun s => D s u) (D s (realOp S.op W u)) s := fun s hs u =>
    (hdH s u).sub (S.hasDerivAt_U_smul W u (hsW s hs))
  have hD0 : ∀ u, D 0 u = 0 := by
    intro u
    simp only [D, hγ0, map_one, Module.End.one_apply, zero_smul, S.U_zero_apply, sub_self]
  have hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u, ‖D s u‖ ≤ 2 * ‖(S.ι.restrictScalars ℝ) u‖ := by
    intro s _ u
    have e : ‖S.ι (ρ (γ s) u)‖ = ‖S.ι u‖ := by
      rw [hι, ← FormCompletion.extendRep_embed b, FormCompletion.norm_extendRep]
    calc ‖D s u‖ ≤ ‖S.ι (ρ (γ s) u)‖ + ‖S.U (s • W) (S.ι u)‖ := norm_sub_le _ _
      _ = 2 * ‖(S.ι.restrictScalars ℝ) u‖ := by
        rw [LinearIsometry.norm_map, e, LinearMap.coe_restrictScalars]
        ring
  refine S.ext_ι (f := S.U W) (g := kRep b ⟨R.exp W, R.exp_mem_maximalCompact hW⟩)
    (S.U W).continuous (kRep b _).continuous (fun w => ?_) x
  have h1 := eq_zero_of_hasDerivAt_op S.R_pos.le S.bound D hD hD0 (by norm_num) hM w
    zero_le_one hRW1
  simp only [D, sub_eq_zero, one_smul] at h1
  have hγ1 : γ 1 = ⟨R.exp W, R.exp_mem_maximalCompact hW⟩ := by
    apply Subtype.ext
    show R.exp ((1 : ℝ) • W) = R.exp W
    rw [one_smul]
  rw [← h1, hγ1, hι]
  simp only [kRep, FormCompletion.extendRep_embed]

end UnitaryCompletion

end Langlands.RealReductive
