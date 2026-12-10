import Langlands.Analysis.FormCompletion
import Langlands.Analysis.SkewExponential
import Langlands.Representation.RealReductive.InfinitesimalFactorialBound

/-!
# The Hilbert completion of an infinitesimally unitary admissible `(𝔤, K)`-module

Let `(ρ, π)` be an admissible `(𝔤_ℂ, K)`-module on `V` for a linear real reductive group, and
`b` a positive definite `K`-invariant Hermitian form on `V` for which every `π(1 ⊗ X)`,
`X ∈ 𝔤`, is skew. This module puts the data on the completion `H` of `V` for `b`:

* `kRep b`: the unitary representation of `K` on `H` extending `ρ`, jointly continuous
  (`continuous_kRep`);
* `skewSeries`: the operators `π(1 ⊗ X)` as a `SkewSeries 𝔤 V H`, whose factorial bound is
  `InfinitesimalBound.exists_word_bound` (`exists_factorialBound`). Its isometries
  `U Z`, `R ‖Z‖ < 1`, are the operators that the construction assigns to `exp Z` in a unitary
  globalization.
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

variable (R π) in
/-- The real-linear map `X ↦ π(1 ⊗ X)` from `𝔤` to the operators on `V`. -/
def lieOp : R.lieAlgebra →ₗ[ℝ] Module.End ℂ V where
  toFun X := π ((1 : ℂ) ⊗ₜ[ℝ] X)
  map_add' X Y := by rw [TensorProduct.tmul_add, map_add]
  map_smul' r X := by
    rw [R.one_tmul_smul, map_smul]
    ext v
    simp

@[simp]
theorem lieOp_apply (X : R.lieAlgebra) : lieOp R π X = π ((1 : ℂ) ⊗ₜ[ℝ] X) := rfl

variable (R) in
/-- The Lie bracket of `𝔤` as a bilinear map. -/
def lieBr : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra →ₗ[ℝ] R.lieAlgebra :=
  LinearMap.mk₂ ℝ (fun X Y => ⁅X, Y⁆) add_lie smul_lie lie_add lie_smul

@[simp]
theorem lieBr_apply (X Y : R.lieAlgebra) : lieBr R X Y = ⁅X, Y⁆ := rfl

theorem lieOp_lie (X Y : R.lieAlgebra) :
    lieOp R π ⁅X, Y⁆ = lieOp R π X * lieOp R π Y - lieOp R π Y * lieOp R π X := by
  simp only [lieOp_apply]
  rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie,
    LieAlgebra.ExtendScalars.bracket_tmul, mul_one]

variable (b : Langlands.InvariantPositiveForm ρ)

/-- The unitary representation of `K` on the completion of `V` for `b`. -/
abbrev kRep := FormCompletion.extendRep b

/-- The representation of `K` on the completion is jointly continuous: the vectors of a
`(𝔤, K)`-module are `K`-finite with continuous coefficients. -/
theorem continuous_kRep (hGK : R.IsGKModule ρ π) :
    Continuous fun p : R.maximalCompact × FormCompletion.Completion b.toInnerProductCore =>
      kRep b p.1 p.2 :=
  FormCompletion.continuous_extendRep b fun x =>
    FormCompletion.continuous_orbit_of_isFiniteVector (FormCompletion.embed _) (hGK.1 x)
      (hGK.2.1 x)

/-- **The factorial bound** for the operators `π(1 ⊗ X)` on the completion. -/
theorem exists_factorialBound (hGK : R.IsGKModule ρ π)
    (hadm : Langlands.Archimedean.IsAdmissibleGKModule ρ)
    (hb : ∀ (Y : R.lieAlgebra) (x y : V),
      b.inner (π ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y + b.inner x (π ((1 : ℂ) ⊗ₜ[ℝ] Y) y) = 0) :
    ∃ c, 0 < c ∧ FactorialBound ((FormCompletion.embed b.toInnerProductCore).restrictScalars ℝ)
      (realOp (lieOp R π)) c := by
  obtain ⟨N, Y, s, hY⟩ := InfinitesimalBound.IsAdapted.exists (R := R)
  have key : ∃ c : ℝ, ∀ v : V, ∃ C : ℝ, ∀ (n : ℕ) (a : Fin n → Fin N),
      ‖FormCompletion.embed b.toInnerProductCore
        ((List.ofFn fun i => π ((1 : ℂ) ⊗ₜ[ℝ] Y (a i))).prod v)‖ ≤ C * c ^ n * n ! := by
    let _ := FormCompletion.coreNormed b.toInnerProductCore
    let _ := FormCompletion.coreInner b.toInnerProductCore
    obtain ⟨c, hc⟩ := InfinitesimalBound.exists_word_bound hGK hadm (fun X x y => by
      change b.inner _ _ = -b.inner _ _
      exact eq_neg_of_add_eq_zero_left (hb X x y)) hY
    refine ⟨c, fun v => ?_⟩
    obtain ⟨C, hC⟩ := hc v
    exact ⟨C, fun n a => (FormCompletion.norm_embed _ _).trans_le (hC n a)⟩
  obtain ⟨c, hc⟩ := key
  refine factorialBound_of_basis Y (c := c) fun v => ?_
  obtain ⟨C, hC⟩ := hc v
  refine ⟨C, fun n a => ?_⟩
  rw [LinearMap.coe_restrictScalars, word_realOp_apply]
  exact hC n a

/-- The operators `π(1 ⊗ X)`, `X ∈ 𝔤`, on the completion of `V` for `b`, as a skew family with
a factorial bound. -/
def skewSeries (hGK : R.IsGKModule ρ π) (hadm : Langlands.Archimedean.IsAdmissibleGKModule ρ)
    (hb : ∀ (Y : R.lieAlgebra) (x y : V),
      b.inner (π ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y + b.inner x (π ((1 : ℂ) ⊗ₜ[ℝ] Y) y) = 0) :
    SkewSeries R.lieAlgebra V (FormCompletion.Completion b.toInnerProductCore) where
  ι := FormCompletion.embed b.toInnerProductCore
  op := lieOp R π
  br := lieBr R
  R := (exists_factorialBound b hGK hadm hb).choose
  R_pos := (exists_factorialBound b hGK hadm hb).choose_spec.1
  bound := (exists_factorialBound b hGK hadm hb).choose_spec.2
  denseRange := FormCompletion.denseRange_embed _
  skew X u u' := by
    rw [FormCompletion.inner_embed, FormCompletion.inner_embed]
    exact eq_neg_of_add_eq_zero_left (hb X u u')
  op_br X Y := lieOp_lie X Y
  br_self X := lie_self X

end UnitaryCompletion

end Langlands.RealReductive
