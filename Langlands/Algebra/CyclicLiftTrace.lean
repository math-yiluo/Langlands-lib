import Langlands.Algebra.SplitCyclicModuleTrace

/-! # Lifts of a cyclic module modulo an annihilator, traces and isolation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.CyclicLift

open SplitCyclicModule

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

section Lift

variable {P Q : Type*} [AddCommGroup P] [Module k P] [Module R P] [IsScalarTower k R P]
  [AddCommGroup Q] [Module k Q] [Module R Q] [IsScalarTower k R Q]

omit [Module k P] [IsScalarTower k R P] in
/-- An element acting by zero on a basis acts by zero. -/
private theorem smul_eq_zero_of_basis {n : ℕ} (b : Module.Basis (Fin n) k Q) (d : R)
    (hd : ∀ i, d • b i = 0) (z : Q) : d • z = 0 := by
  have h : (DistribSMul.toLinearMap k Q d) = 0 := b.ext fun i => hd i
  exact LinearMap.congr_fun h z

/-- If `Q` is finite-dimensional over `k` and semisimple over `R`, `j : P → Q` is injective and
`R`-linear, and `P = R ∙ u`, then `u` has a lift: a `k`-linear map `σ : P → R` with
`σ x • u = x`, which is `R`-linear up to the annihilator of `Q`. -/
def CyclicLiftStatement
    {k R : Type*} [Field k] [Ring R] [Algebra k R] {P Q : Type*} [AddCommGroup P] [Module k P]
    [Module R P] [IsScalarTower k R P] [AddCommGroup Q] [Module k Q] [Module R Q]
    [IsScalarTower k R Q] (j : P →ₗ[R] Q) (u : P) : Prop :=
  Module.Finite k Q → IsSemisimpleModule R Q → Function.Injective j →
    (∀ x : P, ∃ a : R, a • u = x) →
    ∃ σ : P →ₗ[k] R, (∀ x, σ x • u = x) ∧ ∀ (a : R) (x : P) (z : Q), (σ (a • x) - a * σ x) • z = 0

/-- Evaluate on a basis of `Q`: the image of `R` in `Q^n` is semisimple and surjects onto the
cyclic module, so the cyclic evaluation splits; lift the splitting along `R → Q^n`. -/
theorem cyclicLift (j : P →ₗ[R] Q) (u : P) : CyclicLiftStatement (k := k) j u := by
  classical
  intro _ _ hj hu
  let n := Module.finrank k Q
  let b : Module.Basis (Fin n) k Q := Module.finBasis k Q
  let Φ : R →ₗ[R] (Fin n → Q) := LinearMap.pi fun i => LinearMap.toSpanSingleton R Q (b i)
  have hΦ (a : R) (i : Fin n) : Φ a i = a • b i := rfl
  have hker : LinearMap.ker Φ ≤ LinearMap.ker (LinearMap.toSpanSingleton R P u) := by
    intro a ha
    have hz : ∀ z : Q, a • z = 0 := smul_eq_zero_of_basis b a fun i => by
      simpa [hΦ] using congrFun (LinearMap.mem_ker.mp ha) i
    apply LinearMap.mem_ker.mpr
    apply hj
    simpa [LinearMap.toSpanSingleton_apply] using hz (j u)
  let T := LinearMap.range Φ
  let g : T →ₗ[R] P := (LinearMap.ker Φ).liftQ (LinearMap.toSpanSingleton R P u) hker ∘ₗ
    Φ.quotKerEquivRange.symm.toLinearMap
  have hg (a : R) : g ⟨Φ a, ⟨a, rfl⟩⟩ = a • u := by
    have h := LinearMap.quotKerEquivRange_symm_apply_image Φ a ⟨a, rfl⟩
    change (LinearMap.ker Φ).liftQ (LinearMap.toSpanSingleton R P u) hker
      (Φ.quotKerEquivRange.symm ⟨Φ a, ⟨a, rfl⟩⟩) = a • u
    rw [h]
    rfl
  have hgs : Function.Surjective g := by
    intro x
    obtain ⟨a, rfl⟩ := hu x
    exact ⟨_, hg a⟩
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property g hgs LinearMap.id
  have : Module.Finite k P := Module.Finite.of_injective (j.restrictScalars k) hj
  let bP := Module.finBasis k P
  have hpre : ∀ t : T, ∃ a : R, Φ a = t := fun t => t.2
  choose pre hpre using hpre
  let σ : P →ₗ[k] R := bP.constr k fun i => pre (s (bP i))
  have hσ : ∀ x, Φ (σ x) = (s x : Fin n → Q) := by
    have h : (Φ.restrictScalars k) ∘ₗ σ = (T.subtype.restrictScalars k) ∘ₗ (s.restrictScalars k) :=
      bP.ext fun i => by
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, σ, Module.Basis.constr_basis]
        exact hpre _
    exact fun x => LinearMap.congr_fun h x
  have hσT : ∀ x, (⟨Φ (σ x), ⟨σ x, rfl⟩⟩ : T) = s x := fun x => Subtype.ext (hσ x)
  refine ⟨σ, fun x => ?_, fun a x z => ?_⟩
  · rw [← hg, hσT]
    exact LinearMap.congr_fun hs x
  · apply smul_eq_zero_of_basis b
    intro i
    have h : Φ (σ (a • x) - a * σ x) = 0 := by
      rw [map_sub, hσ, ← smul_eq_mul, map_smul Φ, hσ, map_smul s, sub_eq_zero]
      rfl
    simpa [hΦ] using congrFun h i

end Lift

section Trace

variable {P N : Type*} [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]

/-- The homomorphism `x ↦ σ x • y` from a lift satisfying the equivariance on `y`'s module. -/
def homOfLift (σ : P →+ R) (hσ : ∀ (a : R) (x : P) (y : N), σ (a • x) • y = a • (σ x • y))
    (y : N) : P →ₗ[R] N where
  toFun x := σ x • y
  map_add' x x' := by rw [map_add, add_smul]
  map_smul' a x := hσ a x y

@[simp] theorem homOfLift_apply (σ : P →+ R)
    (hσ : ∀ (a : R) (x : P) (y : N), σ (a • x) • y = a • (σ x • y)) (y : N) (x : P) :
    homOfLift σ hσ y x = σ x • y := rfl

variable [Module k N] [IsScalarTower k R N]

/-- `y ↦ (x ↦ σ x • y)` as a map over the coefficient field. -/
def homOfLiftₗ (σ : P →+ R) (hσ : ∀ (a : R) (x : P) (y : N), σ (a • x) • y = a • (σ x • y)) :
    N →ₗ[k] (P →ₗ[R] N) where
  toFun := homOfLift σ hσ
  map_add' y y' := by ext x; exact smul_add (σ x) y y'
  map_smul' r y := by ext x; exact smul_comm (σ x) r y

/-- A lift of a cyclic vector `u` which is equivariant on a finite module `N` projects the
trace of an `R`-linear endomorphism of `N` onto the trace of composition on `Hom_R(P, N)`. -/
def CyclicLiftTraceStatement (u : P) (σ : P →+ R) : Prop :=
  (∀ x, σ x • u = x) → (∀ (a : R) (x : P) (y : N), σ (a • x) • y = a • (σ x • y)) →
    Module.Finite k N → Module.Finite k (P →ₗ[R] N) ∧ ∀ γ : N →ₗ[R] N,
      LinearMap.trace k N (DistribSMul.toLinearMap k N (σ u) ∘ₗ γ.restrictScalars k) =
        LinearMap.trace k (P →ₗ[R] N) (postcompose γ)

/-- Factor `σ u • -` through `Hom_R(P, N)` by evaluation at `u` and `homOfLiftₗ`, and commute
the factors in the trace. -/
theorem cyclicLiftTrace (u : P) (σ : P →+ R) : CyclicLiftTraceStatement (k := k) (N := N) u σ := by
  intro hσu hσ hN
  let E : (P →ₗ[R] N) →ₗ[k] N := evaluate u
  let L : N →ₗ[k] (P →ₗ[R] N) := homOfLiftₗ σ hσ
  have hLE : Function.LeftInverse L E := by
    intro f
    ext x
    change σ x • f u = f x
    rw [← map_smul, hσu]
  have hfin : Module.Finite k (P →ₗ[R] N) := Module.Finite.of_injective E hLE.injective
  refine ⟨hfin, fun γ => ?_⟩
  have hproj : E ∘ₗ L = DistribSMul.toLinearMap k N (σ u) := rfl
  have hpost : L ∘ₗ (γ.restrictScalars k ∘ₗ E) = (postcompose γ : (P →ₗ[R] N) →ₗ[k] _) := by
    ext f x
    change σ x • γ (f u) = γ (f x)
    rw [← map_smul, ← map_smul, hσu]
  rw [← hproj, LinearMap.comp_assoc, LinearMap.trace_comp_comm' (L ∘ₗ γ.restrictScalars k) E,
    LinearMap.comp_assoc, hpost]

end Trace

section Isolation

variable {P S : Type*} [AddCommGroup P] [Module R P] [AddCommGroup S] [Module R S]

omit [Algebra k R] in
/-- The lifted cyclic vector kills a simple module inequivalent to the simple module `P`, when
the lift is equivariant on it. -/
theorem lift_smul_eq_zero [IsSimpleModule R P] [IsSimpleModule R S] (u : P) (σ : P →+ R)
    (hσ : ∀ (a : R) (x : P) (y : S), σ (a • x) • y = a • (σ x • y))
    (h : IsEmpty (P ≃ₗ[R] S)) (y : S) : σ u • y = 0 := by
  by_contra hy
  let f := homOfLift σ hσ y
  have hf : f ≠ 0 := fun hzero => hy (LinearMap.congr_fun hzero u)
  exact h.false (LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf))

omit [Algebra k R] in
/-- Equivariance of a lift on a module passes to its submodules. -/
theorem lift_equivariant_of_injective {N : Type*} [AddCommGroup N] [Module R N] (σ : P →+ R)
    (hσ : ∀ (a : R) (x : P) (y : N), σ (a • x) • y = a • (σ x • y)) (f : S →ₗ[R] N)
    (hf : Function.Injective f) (a : R) (x : P) (y : S) : σ (a • x) • y = a • (σ x • y) := by
  apply hf
  rw [LinearMap.map_smul f, LinearMap.map_smul f, LinearMap.map_smul f, hσ]

end Isolation

end Langlands.Algebra.CyclicLift
