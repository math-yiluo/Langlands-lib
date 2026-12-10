import Langlands.Representation.Archimedean.Kostant.ProductOppositeDualWeightStatement
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

open Module
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Archimedean.Kostant

attribute [local instance 100] LieRing.ofAssociativeRing

open SpecialLinearWeights (eigen_shift map_lie_eq)

universe u v

variable {I : Type*} [DecidableEq I] [Fintype I] {n : I → ℕ}

omit [Fintype I] in
private theorem diagonal_lie_matrixUnit (c : ∀ i, Fin (n i) → ℝ)
    (i : I) (p q : Fin (n i)) :
    ⁅productDiagonalGrading c, unit ℂ n i p q⁆ = ((c i p - c i q : ℝ) : ℂ) • unit ℂ n i p q := by
  have hdiag (a b : Fin (n i)) (hab : a ≠ b) :
      productDiagonalGrading c i a b = 0 := Matrix.diagonal_apply_ne _ hab
  rw [lie_unit, Finset.sum_eq_single p, Finset.sum_eq_single q, ← sub_smul]
  · simp [productDiagonalGrading]
  · intro b _ hb
    rw [hdiag q b (Ne.symm hb), zero_smul]
  · simp
  · intro a _ ha
    rw [hdiag a p ha, zero_smul]
  · simp

/-- Projecting to the highest line along the lower eigenspaces gives a dual
weight vector for the opposite grading. -/
theorem productOppositeDualWeight : ProductOppositeDualWeightStatement.{u, v} := by
  classical
  intro I _ n V _ _ ξ hirr c hc wt v hv
  let H := productDiagonalGrading c
  let A := ξ H
  let topGrade := ∑ i, ∑ p, wt i p * (c i p : ℂ)
  let S := ⨆ t : ℝ, A.eigenspace (topGrade + (t : ℂ))
  let L := Submodule.span ℂ {v}
  let M := ⨆ μ ∈ {μ : ℂ | μ.re < topGrade.re}, A.eigenspace μ
  obtain ⟨hline, hhigh⟩ := productDiagonalGrading_eigenspaces ξ hirr hc hv
  change A.eigenspace topGrade = L at hline
  change ∀ μ, topGrade.re < μ.re → A.eigenspace μ = ⊥ at hhigh
  have hvA : A v = topGrade • v :=
    Module.End.mem_eigenspace_iff.mp (hline.symm ▸ Submodule.mem_span_singleton_self v)
  let b := glBasis ℂ n
  let δ (j : Coord n) := c j.1 j.2.1 - c j.1 j.2.2
  have hshift (j : Coord n) (μ : ℂ) {x : V} (hx : x ∈ A.eigenspace μ) :
      ξ (b j) x ∈ A.eigenspace (μ + (δ j : ℂ)) := by
    have hbr : ⁅H, b j⁆ = (δ j : ℂ) • b j := by
      rw [show b j = unit ℂ n j.1 j.2.1 j.2.2 from glBasis_apply ℂ n j]
      exact diagonal_lie_matrixUnit c _ _ _
    apply Module.End.mem_eigenspace_iff.mpr
    apply eigen_shift (κ := (δ j : ℂ)) _ (Module.End.mem_eigenspace_iff.mp hx)
    rw [map_lie_eq, hbr, map_smul]
  have hS (j : Coord n) : S ≤ S.comap (ξ (b j)) := by
    apply iSup_le
    intro t x hx
    apply Submodule.mem_iSup_of_mem (t + δ j)
    simpa only [Complex.ofReal_add, add_assoc] using hshift j _ hx
  have hSt : S = ⊤ := by
    rcases hirr.2 S (fun X x hx => by
        rw [← b.sum_repr X]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
        exact Submodule.sum_mem S fun j _ => S.smul_mem _ (hS j hx)) with h | h
    · have hmem : v ∈ S := Submodule.mem_iSup_of_mem (0 : ℝ) (by
        simpa only [Complex.ofReal_zero, add_zero] using Module.End.mem_eigenspace_iff.mpr hvA)
      rw [h, Submodule.mem_bot] at hmem
      exact (hv.1 hmem).elim
    · exact h
  have hsum : L ⊔ M = ⊤ := by
    apply top_unique
    rw [← hSt]
    apply iSup_le
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · apply le_sup_of_le_right
      exact le_iSup₂ (f := fun μ (_ : μ.re < topGrade.re) => A.eigenspace μ)
        (topGrade + (t : ℂ))
        (by rw [Complex.add_re, Complex.ofReal_re]; linarith)
    · simpa only [Complex.ofReal_zero, add_zero, hline] using (le_sup_left : L ≤ L ⊔ M)
    · have h := hhigh (topGrade + (t : ℂ)) (by
        simpa only [Complex.add_re, Complex.ofReal_re, lt_add_iff_pos_right] using ht)
      exact h.trans_le bot_le
  have hdisj : Disjoint L M := by
    rw [← hline]
    exact (Module.End.eigenspaces_iSupIndep A).disjoint_biSup
      (x := topGrade) (y := {μ : ℂ | μ.re < topGrade.re})
      (show ¬ topGrade.re < topGrade.re from lt_irrefl _)
  have hq : M.mkQ v ≠ 0 := by
    intro h
    exact hv.1 ((Submodule.disjoint_def.mp hdisj) v (Submodule.mem_span_singleton_self v)
      ((Submodule.Quotient.mk_eq_zero M).mp h))
  obtain ⟨g, hg⟩ := Projective.exists_dual_eq_one ℂ hq
  let f := g.comp M.mkQ
  have hfv : f v = 1 := hg
  have hfM (x : V) (hx : x ∈ M) : f x = 0 := by
    change g (M.mkQ x) = 0
    have h : M.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hx
    rw [h, map_zero]
  refine ⟨f, hfv, ?_, ?_, ?_⟩
  · intro hf
    rw [hf, LinearMap.zero_apply] at hfv
    exact zero_ne_one hfv
  · intro X hX
    have hnegative (j : Coord n) (hj : δ j < 0) : S ≤ M.comap (ξ (b j)) := by
      apply iSup_le
      intro t x hx
      by_cases ht : 0 < t
      · have he := hhigh (topGrade + (t : ℂ)) (by
          simpa only [Complex.add_re, Complex.ofReal_re, lt_add_iff_pos_right] using ht)
        change A.eigenspace (topGrade + (t : ℂ)) = ⊥ at he
        rw [he, Submodule.mem_bot] at hx
        subst x
        exact (M.comap (ξ (b j))).zero_mem
      have hμ : ((topGrade + (t : ℂ)) + (δ j : ℂ)).re < topGrade.re := by
        simp only [Complex.add_re, Complex.ofReal_re]
        linarith [le_of_not_gt ht]
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hμ (hshift j _ hx))
    have hX' (j : Coord n) (hj : 0 ≤ δ j) : b.repr X j = 0 := by
      rw [show b.repr X j = X j.1 j.2.1 j.2.2 from glBasis_repr ℂ n X j]
      exact hX j.1 j.2.1 j.2.2 (neg_le_neg (sub_nonneg.mp hj))
    ext x
    change -(f (ξ X x)) = 0
    apply neg_eq_zero.mpr
    apply hfM
    rw [← b.sum_repr X]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem M fun j _ => by
      by_cases hj : 0 ≤ δ j
      · rw [hX' j hj, zero_smul]
        exact M.zero_mem
      · exact M.smul_mem _ (hnegative j (lt_of_not_ge hj) (hSt.symm ▸ Submodule.mem_top))
  · intro X hX
    have hbr : ⁅H, X⁆ = 0 := by
      funext i
      have hXi : X i = Matrix.diagonal (fun p => X i p p) := by
        ext p q
        by_cases hpq : p = q
        · subst q
          simp
        · simp [hX i p q hpq, Matrix.diagonal_apply_ne _ hpq]
      change Matrix.diagonal (fun p => (c i p : ℂ)) * X i -
        X i * Matrix.diagonal (fun p => (c i p : ℂ)) = 0
      rw [hXi, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      have hmul :
          (fun p => (c i p : ℂ) * X i p p) = (fun p => X i p p * (c i p : ℂ)) :=
        funext fun p => mul_comm _ _
      rw [hmul, sub_self]
    have hX_M : M ≤ M.comap (ξ X) := by
      apply iSup₂_le
      intro μ hμ x hx
      have hrel : A * ξ X - ξ X * A = (0 : ℂ) • ξ X := by
        rw [map_lie_eq, hbr, map_zero, zero_smul]
      have he := eigen_shift hrel (Module.End.mem_eigenspace_iff.mp hx)
      exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ
        (Module.End.mem_eigenspace_iff.mpr (by simpa only [add_zero] using he)))
    ext x
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hsum.symm ▸ Submodule.mem_top (x := x))
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    let d := ∑ i, ∑ p, wt i p * X i p p
    have hdiag : (∑ i, ∑ p, -wt i p * X i p p) = -d := by simp [d, Finset.sum_neg_distrib]
    change -f (ξ X (a • v + z)) = (∑ i, ∑ p, -wt i p * X i p p) * f (a • v + z)
    simp only [map_add]
    rw [hdiag, hfM _ (hX_M hz), hfM _ hz, add_zero, add_zero,
      map_smul, hv.2.2 X hX, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hfv]
    change -(a * (d * 1)) = -d * (a * 1)
    ring

end Langlands.Archimedean.Kostant
