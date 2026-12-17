import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Ring.Action.Group
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Module

/-! # Interpolation of gradients of invariant polynomials -/

set_option autoImplicit false
noncomputable section
namespace Langlands.Ngo.GradientInterpolation
open Matrix

section Matrix
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

lemma det_dvd (A B : Matrix n n R)
    (h : ∀ i, B i ∈ Submodule.span R (Set.range A)) : A.det ∣ B.det := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun R).mp (h i)
  have he : B = Matrix.of c * A := by
    ext i j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.of_apply] using congrFun (hc i).symm j
  rw [he, Matrix.det_mul]
  exact dvd_mul_left _ _

lemma det_dvd_of_one_direction (A B : Matrix n n R) (r : n → R) (a : R)
    (ha : a • r ∈ Submodule.span R (Set.range A))
    (c : n → R) (hc : ∀ i, B i - c i • r ∈ Submodule.span R (Set.range A)) :
    A.det ∣ a * B.det := by
  let M := Submodule.span R (Set.range A)
  suffices h : ∀ s : Finset n, ∀ (N : Matrix n n R),
      (∀ i, N i - (if i ∈ s then c i else 0) • r ∈ M) → A.det ∣ a * N.det from
    h Finset.univ B (by simpa [M])
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro N hN
    exact dvd_mul_of_dvd_right (det_dvd A N (by simpa [M] using hN)) _
  | @insert i s hi ih =>
    intro N hN
    let f := fun j => if j ∈ s then c j else 0
    let T := Matrix.of fun j => N j - (if j ∈ insert i s then c j else 0) • r
    have hT : ∀ j, T j ∈ M := hN
    have ht : T i = N i - c i • r := by ext; simp [T]
    have hn : A.det ∣ a * (N.updateRow i (T i)).det := by
      apply ih
      intro j
      by_cases hj : j = i
      · subst j; simpa [hi] using hT i
      · simpa [hj] using hN j
    have hr : (N.updateRow i r).det = (T.updateRow i r).det := by
      apply det_eq_of_forall_row_eq_smul_add_const f i (by simp [f, hi])
      intro j k
      by_cases hj : j = i
      · subst j; simp [f, hi]
      · by_cases hjs : j ∈ s <;> simp [hj, T, f, hjs]
    have hd := det_dvd A (T.updateRow i (a • r)) (by
      intro j
      by_cases hj : j = i
      · subst j; simpa using ha
      · simpa [hj] using hT j)
    rw [det_updateRow_smul, ← hr] at hd
    have he : N = N.updateRow i (T i + c i • r) := by rw [ht, sub_add_cancel, updateRow_eq_self]
    conv_rhs => rw [he, det_updateRow_add, det_updateRow_smul, mul_add, mul_left_comm a (c i)]
    exact dvd_add hn (dvd_mul_of_dvd_right hd _)

end Matrix

section Trace
variable {R G V : Type*} [CommRing R] [Group G] [Fintype G] [MulSemiringAction G R]
  [AddCommGroup V] [Module R V]
  (d : R → V) (L : Submodule R V)

private def Rel (c : G → R) (u : G → V) : Prop :=
  ∀ x : R, (∑ g : G, ((g • x) • u g + c g • d (g • x))) ∈ L

private lemma shift (hm : ∀ x y, d (x*y) = x • d y + y • d x)
    {c : G → R} {u : G → V} (h : Rel d L c u) (q a : R) :
    Rel d L (fun g => (g • q - a) * c g)
      (fun g => (g • q - a) • u g + c g • d (g • q)) := by
  intro x
  have H := L.sub_mem (h (q * x)) (L.smul_mem a (h x))
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib] at H
  convert H using 1
  apply Finset.sum_congr rfl
  intro g _
  rw [smul_mul', hm]
  module

lemma interpolate (hm : ∀ x y, d (x*y) = x • d y + y • d x) (h1 : d 1 = 0)
    (htrace : ∀ x : R, (∑ g : G, d (g • x)) ∈ L)
    (I : Ideal R) [I.IsPrime] (H : Finset G)
    (hH : ∀ g, g ∈ H ↔ ∀ x : R, g • x - x ∈ I)
    (hu : IsUnit (H.card : R)) :
    ∃ b : R, b ∉ I ∧ ∀ x : R, (∀ g ∈ H, g • x = x) → b • d x ∈ L := by
  classical
  let π := Ideal.Quotient.mk I
  have hc : ∀ s : Finset G, ∃ (c : G → R) (u : G → V),
      Rel d L c u ∧ π (∑ g ∈ H, c g) ≠ 0 ∧
        ∀ g ∈ s, g ∉ H → c g = 0 ∧ u g = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1, fun _ => 0, fun x => ?_, ?_, by simp⟩
      · simpa using htrace x
      · simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using (hu.map π).ne_zero
    | @insert g s _ ih =>
      obtain ⟨c, u, h, hn, hz⟩ := ih
      by_cases hg : g ∈ H
      · exact ⟨c, u, h, hn, by
          intro j hj hne
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact (hne hg).elim
          · exact hz j hj hne⟩
      obtain ⟨q, hq⟩ := not_forall.mp (mt (hH g).mpr hg)
      let a := g • q
      have hqa : π q - π a ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt Ideal.Quotient.eq.mp hq))
      refine ⟨_, _, shift d L hm (shift d L hm h q a) q a, ?_, ?_⟩
      · have he : π (∑ j ∈ H, (j • q - a) * ((j • q - a) * c j)) =
            (π q - π a) * ((π q - π a) * π (∑ j ∈ H, c j)) := by
          rw [map_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          have hjq : π (j • q) = π q := Ideal.Quotient.eq.mpr ((hH j).mp hj q)
          rw [map_mul, map_mul, map_sub, hjq]
        rw [he]
        exact mul_ne_zero hqa (mul_ne_zero hqa hn)
      · intro j hj hj'
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp [a]
        · obtain ⟨hjc, hju⟩ := hz j hj hj'
          simp [hjc, hju]
  obtain ⟨c, u, h, hn, hz⟩ := hc Finset.univ
  have hh (x : R) (hx : ∀ g ∈ H, g • x = x) :
      x • (∑ g ∈ H, u g) + (∑ g ∈ H, c g) • d x ∈ L := by
    have he := h x
    rw [← Finset.sum_subset (Finset.subset_univ H) (by
      intro g hg hgn
      obtain ⟨hgc, hgu⟩ := hz g hg hgn
      simp [hgc, hgu])] at he
    rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    convert he using 1
    apply Finset.sum_congr rfl
    intro g hg
    rw [hx g hg]
  have huu : (∑ g ∈ H, u g) ∈ L := by simpa [h1] using hh 1 (fun g _ => smul_one g)
  refine ⟨_, mt Ideal.Quotient.eq_zero_iff_mem.mpr hn, fun x hx => ?_⟩
  exact (L.add_mem_iff_right (L.smul_mem x huu)).mp (hh x hx)

end Trace
end Langlands.Ngo.GradientInterpolation
