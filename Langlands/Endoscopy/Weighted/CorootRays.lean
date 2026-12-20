import Langlands.Endoscopy.Weighted.CorootChamber

/-! # Recognizing simple coroot lines by linear tests -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Submodule InducedDiagramProof IsAddIndecomposable

variable {V I J : Type*} [AddCommGroup V] [Module ℚ V]

/-- Independent positive vectors on given lines. A linear test nonnegative on the
vectors is nonnegative on every positive ray, and if its zero vectors in the
family lie in a subspace, all its zeros on those rays lie there too. -/
structure SimpleRays (p : V →ₗ[ℚ] ℚ) (L : Set (Submodule ℚ V)) (v : I → V) : Prop where
  independent : LinearIndependent ℚ v
  positive : ∀ i, 0 < p (v i)
  mem : ∀ i, ℚ ∙ v i ∈ L
  test : ∀ (l : V →ₗ[ℚ] ℚ) (U : Submodule ℚ V),
    (∀ i, 0 ≤ l (v i) ∧ (l (v i) = 0 → v i ∈ U)) →
    ∀ x, ℚ ∙ x ∈ L → 0 < p x → 0 ≤ l x ∧ (l x = 0 → x ∈ U)

namespace SimpleRays
variable {p : V →ₗ[ℚ] ℚ} {L : Set (Submodule ℚ V)} {v : I → V} {w : J → V}
  (a : SimpleRays p L v) (b : SimpleRays p L w)

include a in
private theorem injective : Function.Injective (fun i => ℚ ∙ v i) := by
  intro i j h
  change ℚ ∙ v i = ℚ ∙ v j at h
  have hi : v i ∈ ℚ ∙ v j := h ▸ mem_span_singleton_self (v i)
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hi
  exact a.independent.eq_of_smul_apply_eq_smul_apply 1 c i j one_ne_zero
    ((one_smul ℚ _).trans hc.symm)

include a b in
private theorem subset : Set.range (fun i => ℚ ∙ v i) ⊆ Set.range (fun j => ℚ ∙ w j) := by
  classical
  rintro _ ⟨i, rfl⟩
  let t (k : I) : ℚ := if k = i then 0 else 1
  obtain ⟨l, hl⟩ := ((Module.Basis.span a.independent).constr ℚ t).exists_extend
  have he (k : I) : l (v k) = t k := by
    have h := DFunLike.congr_fun hl ((Module.Basis.span a.independent) k)
    rw [Module.Basis.constr_basis, Module.Basis.span_apply] at h
    exact h
  have hf (k : I) : 0 ≤ l (v k) ∧ (l (v k) = 0 → v k ∈ ℚ ∙ v i) := by
    rw [he]
    by_cases h : k = i
    · subst k
      exact ⟨by simp [t], fun _ => mem_span_singleton_self _⟩
    · simp [t, h]
  have hg (j : J) := a.test l _ hf _ (b.mem j) (b.positive j)
  by_cases hz : ∃ j, l (w j) = 0
  · obtain ⟨j, hj⟩ := hz
    obtain ⟨c, hc⟩ := mem_span_singleton.mp ((hg j).2 hj)
    have hne : c ≠ 0 := fun h => b.independent.ne_zero j (by rw [← hc, h, zero_smul])
    refine ⟨j, ?_⟩
    change ℚ ∙ w j = ℚ ∙ v i
    rw [← hc, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hne)]
  · have h : v i ∈ (⊥ : Submodule ℚ V) :=
      (b.test l ⊥ (fun j => ⟨(hg j).1, fun h => (hz ⟨j, h⟩).elim⟩) _ (a.mem i)
        (a.positive i)).2 (by simp [he, t])
    exact (a.independent.ne_zero i h).elim

include a b in
/-- The lines of all coroots together with the positivity test determine
the simple vectors up to permutation and positive rescaling. -/
theorem matching : ∃ (e : I ≃ J) (c : I → ℚ), (∀ i, 0 < c i) ∧
    ∀ i, v i = c i • w (e i) := by
  have hr := Set.Subset.antisymm (a.subset b) (b.subset a)
  let u := (Equiv.ofInjective _ a.injective).trans
    (Equiv.subtypeEquivRight (Set.ext_iff.mp hr))
  let e := u.trans (Equiv.ofInjective _ b.injective).symm
  have he (i : I) : ℚ ∙ w (e i) = ℚ ∙ v i := Equiv.apply_ofInjective_symm b.injective (u i)
  have h (i : I) : v i ∈ ℚ ∙ w (e i) := by rw [he]; exact mem_span_singleton_self _
  choose c hc using fun i => mem_span_singleton.mp (h i)
  refine ⟨e, c, fun i => ?_, fun i => (hc i).symm⟩
  have hi := a.positive i
  rw [← hc i, map_smul, smul_eq_mul] at hi
  exact pos_of_mul_pos_left hi (b.positive _).le

end SimpleRays

namespace CorootChamber
variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ : Γ →* D.datum.Aut} {S R : Set D.I}
  (C : CorootChamber ρ S R)

private theorem signed (i : R) : D.datum.coroot i.val ∈ AddSubmonoid.closure (Set.range C.vec) ∨
    -D.datum.coroot i.val ∈ AddSubmonoid.closure (Set.range C.vec) := by
  let P := subDatum R C.closed.reflect
  let := P.indexNeg
  have he : Set.range C.vec = P.coroot '' baseOf P.coroot C.f.toAddMonoidHom :=
    (Set.image_eq_range P.coroot (baseOf P.coroot C.f.toAddMonoidHom)).symm
  rw [he]
  exact mem_or_neg_mem_closure_baseOf P.coroot C.f.toAddMonoidHom i (C.regular i i.property)
    (by simp)

/-- Embed the integral basis in a common rational space. -/
def vectors (e : D.YQ ≃ₗ[ℚ] V) (i : C.simple) : V := e (ratMap D.Y (C.vec i))

theorem simpleRays (e : D.YQ ≃ₗ[ℚ] V) (p : V →ₗ[ℚ] ℚ)
    (hp : ∀ i : C.simple, 0 < p (C.vectors e i)) :
    SimpleRays p ((fun x => ℚ ∙ e x) '' D.coroots R) (C.vectors e) := by
  have hi : LinearIndependent ℚ (fun i => ratMap D.Y (C.vec i)) :=
    Module.Flat.linearIndependent_one_tmul (S := ℚ) C.independent
  refine ⟨hi.map_injOn e.toLinearMap e.injective.injOn, hp, fun i =>
    ⟨_, ⟨_, i.val.property, rfl⟩, rfl⟩, ?_⟩
  intro l U h x hx hpx
  obtain ⟨_, ⟨i, hi, rfl⟩, he⟩ := hx
  let T : D.Y →ₗ[ℤ] V := (e.toLinearMap.restrictScalars ℤ).comp (ratMap D.Y)
  change ℚ ∙ T (D.datum.coroot i) = ℚ ∙ x at he
  have aux (y : D.Y) (hy : y ∈ AddSubmonoid.closure (Set.range C.vec)) :
      0 ≤ p (T y) ∧ 0 ≤ l (T y) ∧ (l (T y) = 0 → T y ∈ U) := by
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact ⟨(hp j).le, h j⟩
    | zero => simp
    | add y z _ _ hy hz =>
      rw [map_add, map_add, map_add]
      refine ⟨add_nonneg hy.1 hz.1, add_nonneg hy.2.1 hz.2.1, fun h0 => ?_⟩
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg hy.2.1 hz.2.1).mp h0
      exact U.add_mem (hy.2.2 h1) (hz.2.2 h2)
  have transport (y : D.Y) (hy : y ∈ AddSubmonoid.closure (Set.range C.vec))
      (hx : x ∈ ℚ ∙ T y) : 0 ≤ l x ∧ (l x = 0 → x ∈ U) := by
    obtain ⟨c, hc⟩ := mem_span_singleton.mp hx
    have ⟨hy1, hy2, hy3⟩ := aux y hy
    rw [← hc, map_smul, smul_eq_mul] at hpx ⊢
    have hc' := pos_of_mul_pos_left hpx hy1
    exact ⟨mul_nonneg hc'.le hy2, fun h0 => U.smul_mem c (hy3 ((mul_eq_zero.mp h0).resolve_left hc'.ne'))⟩
  rcases C.signed ⟨i, hi⟩ with hpos|hneg
  · exact transport _ hpos (by rw [he]; exact mem_span_singleton_self _)
  · apply transport _ hneg
    change x ∈ ℚ ∙ T (-D.datum.coroot i)
    rw [map_neg, ← neg_one_smul ℚ, span_singleton_smul_eq (isUnit_one.neg), he]
    exact mem_span_singleton_self _

end CorootChamber
end Langlands.Endoscopy.Weighted
