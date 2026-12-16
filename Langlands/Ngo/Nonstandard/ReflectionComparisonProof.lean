import Langlands.Ngo.Nonstandard.WeylComparison
import Mathlib.Tactic.Abel

/-! # Corresponding root lines and rational reflections -/

noncomputable section

open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

private abbrev rt (D : BasedDatum) (i : D.I) := ratMap D.X (D.datum.root i)
private abbrev crt (D : BasedDatum) (i : D.I) := ratMap D.Y (D.datum.coroot i)

private lemma pairing_rat (D : BasedDatum) (x : D.X) (y : D.Y) :
    D.pairing (ratMap D.X x) (ratMap D.Y y) = (D.datum.toLinearMap x y : ℚ) := by
  change (1 : ℚ) • ((1 : ℚ) • algebraMap ℤ ℚ (D.datum.toLinearMap x y)) = _
  simp

private lemma pairing_two (D : BasedDatum) (i : D.I) : D.pairing (rt D i) (crt D i) = 2 := by
  rw [rt, crt, pairing_rat, RootPairing.root_coroot_two]
  simp

private lemma reflection_rat (D : BasedDatum) (i : D.I) (x : D.XQ) :
    (D.datum.reflection i).baseChange ℤ ℚ _ _ x = x - D.pairing x (crt D i) • rt D i := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
      rw [map_add, hx, hy, map_add, LinearMap.add_apply, add_smul]
      abel
  | tmul q x =>
      have he : q ⊗ₜ[ℤ] x = q • ratMap D.X x := by
        change _ = q • ((1 : ℚ) ⊗ₜ[ℤ] x)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, ← smul_sub]
      congr 1
      change ratMap D.X (D.datum.reflection i x) = _
      rw [RootPairing.reflection_apply, map_sub, map_smul, crt, pairing_rat,
        Int.cast_smul_eq_zsmul]
      rfl

private def OnCorootLine (D : BasedDatum) (y : D.YQ) : Prop :=
  ∃ c ∈ D.coroots Set.univ, y ∈ ℚ ∙ c

private lemma on_push {A B : BasedDatum} (ψ : Isogeny A B) (y : A.YQ) :
    OnCorootLine A y ↔ OnCorootLine B (ψ.push y) := by
  constructor
  · rintro ⟨c, hc, hy⟩
    have h : ℚ ∙ ψ.push c ∈ (fun z => ℚ ∙ z) '' B.coroots Set.univ := by
      rw [← ψ.coroots]
      exact ⟨c, hc, rfl⟩
    obtain ⟨z, hz, he⟩ := h
    refine ⟨z, hz, ?_⟩
    change ℚ ∙ z = ℚ ∙ ψ.push c at he
    rw [he]
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.mem_span_singleton.mpr ⟨q, (map_smul ψ.push q c).symm⟩
  · rintro ⟨z, hz, hy⟩
    have h : ℚ ∙ z ∈ (fun c => ℚ ∙ ψ.push c) '' A.coroots Set.univ := by
      rw [ψ.coroots]
      exact ⟨z, hz, rfl⟩
    obtain ⟨c, hc, he⟩ := h
    rw [← he] at hy
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c, hc, Submodule.mem_span_singleton.mpr
      ⟨q, ψ.push.injective ((map_smul ψ.push q c).trans hq)⟩⟩

private lemma on_coreflection (D : BasedDatum) (i : D.I) {y : D.YQ} (hy : OnCorootLine D y) :
    OnCorootLine D (y - D.pairing (rt D i) y • crt D i) := by
  obtain ⟨_, ⟨k, _, rfl⟩, h⟩ := hy
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp h
  refine ⟨crt D (D.datum.reflectionPerm i k), ⟨_, Set.mem_univ _, rfl⟩,
    Submodule.mem_span_singleton.mpr ⟨q, ?_⟩⟩
  change _ = q • crt D k - D.pairing (rt D i) (q • crt D k) • crt D i
  rw [map_smul, smul_eq_mul, mul_smul, ← smul_sub, rt, crt, crt, crt, pairing_rat,
    RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot,
    map_sub, map_smul, Int.cast_smul_eq_zsmul]
  rfl

private lemma finite_section (D : BasedDatum) (φ : D.YQ →ₗ[ℚ] ℚ) :
    {y | OnCorootLine D y ∧ φ y = 2}.Finite := by
  apply (Set.finite_range (fun i : D.I => (2 / φ (crt D i)) • crt D i)).subset
  rintro y ⟨⟨_, ⟨i, _, rfl⟩, hi⟩, hy⟩
  change y ∈ ℚ ∙ crt D i at hi
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hi
  rw [map_smul, smul_eq_mul] at hy
  have hne : φ (crt D i) ≠ 0 := by
    intro h
    simp [h] at hy
  exact ⟨i, congrArg (fun t : ℚ => t • crt D i) ((div_eq_iff hne).mpr hy.symm)⟩

private lemma translation_zero {V : Type*} [AddCommGroup V] [Module ℚ V]
    {S : Set V} (hs : S.Finite) {a : V} (ha : a ∈ S) (d : V)
    (h : ∀ y ∈ S, y + d ∈ S) : d = 0 := by
  have horbit : Set.MapsTo (fun n : ℕ => a + (n : ℚ) • d) Set.univ S := by
    intro n hn
    clear hn
    induction n with
    | zero => simpa using ha
    | succ n ih => simpa only [Nat.cast_succ, add_smul, one_smul, ← add_assoc] using h _ ih
  obtain ⟨m, _, n, _, hmn, he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo horbit hs
  by_contra hd
  exact hmn (Nat.cast_injective (R := ℚ) (smul_left_injective ℚ hd (add_left_cancel he)))

/-- On the section where the common root takes value two, the product of the two
coreflections is a translation. Finiteness forces it to be trivial. -/
private lemma coroot_eq (A : BasedDatum) (i : A.I) (c : A.YQ)
    (hc : A.pairing (rt A i) c = 2)
    (hr : ∀ y, OnCorootLine A y → OnCorootLine A (y - A.pairing (rt A i) y • c)) :
    crt A i = c := by
  let φ := A.pairing (rt A i)
  have ha : OnCorootLine A (crt A i) :=
    ⟨crt A i, ⟨i, Set.mem_univ _, rfl⟩, Submodule.mem_span_singleton_self _⟩
  have hi : φ (crt A i) = 2 := pairing_two A i
  apply smul_right_injective A.YQ (show (2 : ℚ) ≠ 0 by decide)
  apply sub_eq_zero.mp
  apply translation_zero (finite_section A φ) ⟨ha, hi⟩
  rintro y ⟨hy, hy2⟩
  constructor
  · have hr' := on_coreflection A i (hr y hy)
    change OnCorootLine A (y - φ y • c - φ (y - φ y • c) • crt A i) at hr'
    have hc' : φ c = 2 := hc
    rw [hy2, map_sub, hy2, map_smul, hc', smul_eq_mul,
      show (2 : ℚ) - 2 * 2 = -2 by rw [mul_two, ← sub_sub, sub_self, zero_sub], neg_smul, sub_neg_eq_add] at hr'
    rwa [← add_sub_assoc, add_sub_right_comm]
  · change φ (y + _) = 2
    have hc' : φ c = 2 := hc
    rw [map_add, map_sub, map_smul, map_smul, hi, hc', sub_self, add_zero, hy2]

/-- The isogeny conjugates the two rational reflections on any matching root lines. -/
theorem reflectionComparison {A B : BasedDatum} (ψ : Isogeny A B) :
    ReflectionComparisonStatement ψ := by
  intro i j hij x
  have hm : ψ.pull (rt B j) ∈ ℚ ∙ rt A i := by
    change ℚ ∙ ψ.pull (rt B j) = ℚ ∙ rt A i at hij
    rw [← hij]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp hm
  have ht (y : A.YQ) : B.pairing (rt B j) (ψ.push y) = u * A.pairing (rt A i) y := by
    rw [← ψ.transpose, ← hu, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hc : crt A i = u • ψ.push.symm (crt B j) := by
    apply coroot_eq
    · rw [map_smul, smul_eq_mul, ← ht, LinearEquiv.apply_symm_apply, pairing_two]
    · intro y hy
      apply (on_push ψ _).mpr
      rw [map_sub, map_smul, map_smul, LinearEquiv.apply_symm_apply, ← mul_smul, mul_comm, ← ht]
      exact on_coreflection B j ((on_push ψ _).mp hy)
  rw [reflection_rat, reflection_rat, map_sub, map_smul, ← hu, hc, map_smul, smul_eq_mul,
    ψ.transpose, LinearEquiv.apply_symm_apply, mul_smul, smul_comm]

end Langlands.Ngo.Nonstandard
