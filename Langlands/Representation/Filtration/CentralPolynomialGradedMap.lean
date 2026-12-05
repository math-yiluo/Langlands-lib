import Langlands.Representation.Filtration.CentralEigenspaceSplitting

/-!
# A nonzero graded map separated by a central element

Let `z` be a central element acting on a representation `A` with a finite filtration. Suppose
that `z` acts on one nonzero graded piece by a scalar `c`, and that on every other graded piece
the action of `z` is annihilated by a polynomial that does not vanish at `c`. Then the projection
to the distinguished graded piece, composed with a polynomial in `z`, is a nonzero intertwiner.
-/

noncomputable section

open Polynomial

namespace Langlands.CentralEigenspaceSplitting

universe uK uG uV uW

variable {k : Type uK} [Field k] {G : Type uG} [Monoid G] {A : Rep.{uV} k G} {n : ℕ}

/-- The product of the polynomials `p i` over the graded indices `i` with `a ≤ i < b`. -/
def intervalProd (p : Fin n → k[X]) (a b : ℕ) : k[X] :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val < b), p i

theorem intervalProd_of_le (p : Fin n → k[X]) {a b : ℕ} (h : b ≤ a) :
    intervalProd p a b = 1 := by
  unfold intervalProd
  refine Finset.prod_eq_one fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  omega

theorem intervalProd_succ (p : Fin n → k[X]) {a : ℕ} (i : Fin n) (h : a ≤ i.val) :
    intervalProd p a (i.val + 1) = intervalProd p a i.val * p i := by
  unfold intervalProd
  have hset : Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.prod_insert (by simp), mul_comm]

/-- The value of an interval product at a scalar is nonzero when every factor in the interval
is nonzero there. -/
theorem eval_intervalProd_ne_zero (p : Fin n → k[X]) (c : k) {a b : ℕ}
    (h : ∀ i : Fin n, a ≤ i.val → i.val < b → (p i).eval c ≠ 0) :
    (intervalProd p a b).eval c ≠ 0 := by
  unfold intervalProd
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact h i hi.1 hi.2

/-- A polynomial killing the action of `z` on the `i`-th graded piece maps the step `i + 1`
into the step `i`. -/
theorem aeval_mem_of_graded (s : ObjectRepFiltration A n) (z : G) (i : Fin n) (p : k[X])
    (hp : aeval ((s.gradedRepresentation i).ρ z) p = 0) {v : A}
    (hv : v ∈ s.subrepresentation i.succ) :
    aeval (A.ρ z) p v ∈ s.subrepresentation i.castSucc := by
  let S := s.subrepresentation i.succ
  let w : S.toSubmodule := ⟨v, hv⟩
  have h1 : subrepInclusion S (aeval (S.toRepresentation z) p w) = aeval (A.ρ z) p v :=
    intertwining_aeval (subrepInclusion S) z p w
  have h2 := intertwining_aeval (s.gradedProjection i).hom z p w
  rw [hp, LinearMap.zero_apply] at h2
  rw [← h1]
  exact (gradedProjection_eq_zero_iff s i _).mp h2

/-- The interval product of polynomials killing the graded pieces maps the step `b` into the
step `a`. -/
theorem aeval_intervalProd_mem (s : ObjectRepFiltration A n) (z : G) (p : Fin n → k[X])
    (b : Fin (n + 1)) : ∀ a : Fin (n + 1), a ≤ b →
      (∀ i : Fin n, a.val ≤ i.val → i.val < b.val →
        aeval ((s.gradedRepresentation i).ρ z) (p i) = 0) →
      ∀ v ∈ s.subrepresentation b, aeval (A.ρ z) (intervalProd p a b) v ∈
        s.subrepresentation a := by
  induction b using Fin.induction with
  | zero =>
    intro a ha _ v hv
    have ha0 : a = 0 := le_antisymm ha (Fin.zero_le _)
    subst ha0
    rw [intervalProd_of_le p le_rfl, map_one, Module.End.one_apply]
    exact hv
  | succ i ih =>
    intro a ha hp v hv
    rcases ha.lt_or_eq with hlt | heq
    · have hle : a ≤ i.castSucc := Fin.le_castSucc_iff.mpr hlt
      have hai : (a : ℕ) ≤ i.val := hle
      rw [Fin.val_succ, intervalProd_succ p i hai, map_mul, Module.End.mul_apply]
      refine ih a hle (fun j hj hj' => hp j hj (by
        simp only [Fin.val_succ, Fin.val_castSucc] at *; omega)) _ ?_
      exact aeval_mem_of_graded s z i (p i) (hp i hai (by rw [Fin.val_succ]; omega)) hv
    · subst heq
      rw [intervalProd_of_le p le_rfl, map_one, Module.End.one_apply]
      exact hv

/-- A linear map intertwining two endomorphisms intertwines every polynomial in them. -/
theorem aeval_map_apply {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (L : V →ₗ[k] W) (S : Module.End k V) (T : Module.End k W)
    (h : ∀ v, L (S v) = T (L v)) (p : k[X]) (v : V) :
    L (aeval S p v) = aeval T p (L v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial m a =>
    have hpow : ∀ (j : ℕ) (v : V), L ((S ^ j) v) = (T ^ j) (L v) := by
      intro j
      induction j with
      | zero => intro v; rfl
      | succ j ih =>
        intro v
        rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ', Module.End.mul_apply]
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul,
      hpow]

/-- If an injective linear map intertwines `S` with `T`, every polynomial annihilating `T`
annihilates `S`. -/
theorem aeval_eq_zero_of_injective_linearMap {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (L : V →ₗ[k] W) (hL : Function.Injective L)
    (S : Module.End k V) (T : Module.End k W) (h : ∀ v, L (S v) = T (L v)) (p : k[X])
    (hp : aeval T p = 0) : aeval S p = 0 := by
  ext v
  apply hL
  rw [aeval_map_apply L S T h p v, hp, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- Scaling an endomorphism by a unit rescales the variable of an annihilating polynomial. -/
theorem aeval_comp_smul_eq_zero {V : Type*} [AddCommGroup V] [Module k V]
    (T : Module.End k V) (c : k) (hc : c ≠ 0) (p : k[X]) (hp : aeval T p = 0) :
    aeval (c • T) (p.comp (C c⁻¹ * X)) = 0 := by
  rw [aeval_comp, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul, hp]

/-- A polynomial in a central element commutes with the whole action. -/
theorem aeval_central_apply {V : Type uW} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (z : G)
    (hz : ∀ g, z * g = g * z) (p : k[X]) (g : G) (v : V) :
    aeval (ρ z) p (ρ g v) = ρ g (aeval (ρ z) p v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial m a =>
    have hpow : ∀ j : ℕ, (ρ z ^ j) (ρ g v) = ρ g ((ρ z ^ j) v) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply,
          ← Module.End.mul_apply (ρ z), ← map_mul, hz g, map_mul, Module.End.mul_apply]
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul,
      hpow]

/-- **A nonzero map to a graded piece with a separated scalar.** Let `z` be central, `j₀` a
graded index with nonzero graded piece on which `z` acts by the scalar `c`. Assume that on each
graded piece `j ≠ j₀` the polynomial `p j` annihilates the action of `z` and does not vanish at
`c`. Then there is a nonzero intertwiner from `A` to the graded piece `j₀`. -/
theorem exists_gradedMap_ne_zero (s : ObjectRepFiltration A n) (z : G)
    (hz : ∀ g, z * g = g * z) (j₀ : Fin n) (p : Fin n → k[X]) (c : k)
    (hp : ∀ j, j ≠ j₀ → aeval ((s.gradedRepresentation j).ρ z) (p j) = 0)
    (hc : ∀ j, j ≠ j₀ → (p j).eval c ≠ 0)
    (hQ : ∀ q, (s.gradedRepresentation j₀).ρ z q = c • q)
    (hne : ∃ q : s.gradedRepresentation j₀, q ≠ 0) :
    ∃ (ψ : A.ρ.IntertwiningMap (s.gradedRepresentation j₀).ρ) (v : A), ψ v ≠ 0 := by
  classical
  let Phi := intervalProd p (j₀.val + 1) n
  let T : Module.End k A := aeval (A.ρ z) Phi
  have hT : ∀ v : A, T v ∈ s.subrepresentation j₀.succ := by
    intro v
    have h := aeval_intervalProd_mem s z p (Fin.last n) j₀.succ (Fin.le_last _)
      (fun i hi hi' => hp i (by
        intro h
        subst h
        rw [Fin.val_succ] at hi
        omega)) v (by rw [s.subrepresentation_last]; exact mem_top v)
    simpa [Fin.val_succ, Fin.val_last, Phi, T] using h
  let S := s.subrepresentation j₀.succ
  let Tc : A →ₗ[k] S.toSubmodule := T.codRestrict S.toSubmodule hT
  let ψ : A.ρ.IntertwiningMap (s.gradedRepresentation j₀).ρ :=
    { toLinearMap := (s.gradedProjection j₀).hom.toLinearMap ∘ₗ Tc
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro v
        change (s.gradedProjection j₀).hom (Tc (A.ρ g v)) =
          (s.gradedRepresentation j₀).ρ g ((s.gradedProjection j₀).hom (Tc v))
        rw [← Rep.hom_comm_apply (s.gradedProjection j₀) g (Tc v)]
        congr 1
        apply Subtype.ext
        exact aeval_central_apply A.ρ z hz Phi g v }
  obtain ⟨q, hq⟩ := hne
  obtain ⟨w, hw⟩ := s.gradedProjection_surjective j₀ q
  refine ⟨ψ, (w : A), ?_⟩
  have hTw : Tc (w : A) = aeval (S.toRepresentation z) Phi w := by
    apply Subtype.ext
    exact (intertwining_aeval (subrepInclusion S) z Phi w).symm
  have hψ : ψ (w : A) = Phi.eval c • q := by
    change (s.gradedProjection j₀).hom (Tc (w : A)) = _
    rw [hTw, intertwining_aeval (s.gradedProjection j₀).hom z Phi w, hw]
    exact Module.End.aeval_apply_of_mem_apply_eq_smul (hQ q)
  rw [hψ]
  refine smul_ne_zero (eval_intervalProd_ne_zero p c fun i hi _ => hc i ?_) hq
  intro h
  subst h
  omega

end Langlands.CentralEigenspaceSplitting
