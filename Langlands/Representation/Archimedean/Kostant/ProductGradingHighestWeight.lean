import Langlands.Representation.Archimedean.HighestWeightCyclicIntertwiner
import Langlands.Representation.Archimedean.Kostant.ProductHighestWeight
import Mathlib.Data.Fin.Tuple.Sort

/-! # The extremal eigenspace for a regular diagonal grading -/

noncomputable section

open scoped BigOperators
open Module

set_option autoImplicit false

namespace Langlands.Archimedean.Kostant

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] {n : I → ℕ}

/-- The product of diagonal matrices with the prescribed real entries. -/
def productDiagonalGrading (c : ∀ i, Fin (n i) → ℝ) : GLProd ℂ n :=
  fun i => Matrix.diagonal fun p => (c i p : ℂ)

private theorem productDiagonalGrading_lie_unit (c : ∀ i, Fin (n i) → ℝ)
    (i : I) (p q : Fin (n i)) :
    ⁅productDiagonalGrading c, unit ℂ n i p q⁆ = ((c i p - c i q : ℝ) : ℂ) • unit ℂ n i p q := by
  have hdiag (j : I) (a b : Fin (n j)) (hab : a ≠ b) :
      productDiagonalGrading c j a b = 0 := Matrix.diagonal_apply_ne _ hab
  rw [lie_unit, Finset.sum_eq_single p, Finset.sum_eq_single q, ← sub_smul]
  · simp [productDiagonalGrading]
  · intro b _ hb
    rw [hdiag i q b (Ne.symm hb), zero_smul]
  · simp
  · intro a _ ha
    rw [hdiag i a p ha, zero_smul]
  · simp

private theorem unit_diagonal_entry (i j : I) (p : Fin (n i)) (a b : Fin (n j)) (hab : a ≠ b) :
    unit ℂ n i p p j a b = 0 := by
  by_cases hj : j = i
  · subst j
    simp only [unit, Pi.single_eq_same, Matrix.single_apply, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact (hab rfl).elim
  · simp [unit, Pi.single_eq_of_ne hj]

variable [Fintype I] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- In the order given by the regular diagonal entries `c`, a highest weight
vector is killed by the positive root spaces and transforms by `wt` on diagonal matrices. -/
def IsProductHighestWeightVectorFor (ξ : GLProd ℂ n →ₗ⁅ℂ⁆ Module.End ℂ V)
    (c : ∀ i, Fin (n i) → ℝ) (wt : ∀ i, Fin (n i) → ℂ) (v : V) : Prop :=
  v ≠ 0 ∧
    (∀ X : GLProd ℂ n, (∀ (i : I) (a b : Fin (n i)), c i a ≤ c i b → X i a b = 0) →
      ξ X v = 0) ∧
    ∀ X : GLProd ℂ n, (∀ (i : I) (a b : Fin (n i)), a ≠ b → X i a b = 0) →
      ξ X v = (∑ i, ∑ p, wt i p * X i p p) • v

omit [DecidableEq I] in
/-- The upper triangular highest weight convention is the convention for any
strictly decreasing diagonal grading. -/
theorem IsProductHighestWeightVector.for_grading {ξ : GLProd ℂ n →ₗ⁅ℂ⁆ Module.End ℂ V}
    {wt : ∀ i, Fin (n i) → ℂ} {v : V} (hv : IsProductHighestWeightVector ξ wt v)
    {c : ∀ i, Fin (n i) → ℝ} (hc : ∀ i, StrictAnti (c i)) :
    IsProductHighestWeightVectorFor ξ c wt v :=
  ⟨hv.1, fun X hX => hv.2.1 X fun i a b hab => hX i a b ((hc i).antitone hab), hv.2.2⟩

omit [DecidableEq I] in
/-- In an irreducible highest weight module the extremal eigenspace of the
diagonal grading is the highest weight line. The higher eigenspaces vanish. -/
theorem productDiagonalGrading_eigenspaces (ξ : GLProd ℂ n →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hirr : IsIrreducibleLieRepresentation ξ)
    {c : ∀ i, Fin (n i) → ℝ} (hc : ∀ i, Function.Injective (c i))
    {wt : ∀ i, Fin (n i) → ℂ} {v : V} (hv : IsProductHighestWeightVectorFor ξ c wt v) :
    let A := ξ (productDiagonalGrading c)
    let lam := ∑ i, ∑ p, wt i p * (c i p : ℂ)
    A.eigenspace lam = Submodule.span ℂ {v} ∧
      ∀ μ : ℂ, lam.re < μ.re → A.eigenspace μ = ⊥ := by
  classical
  let H := productDiagonalGrading c
  let A := ξ H
  let lam := ∑ i, ∑ p, wt i p * (c i p : ℂ)
  change A.eigenspace lam = Submodule.span ℂ {v} ∧
    ∀ μ : ℂ, lam.re < μ.re → A.eigenspace μ = ⊥
  obtain ⟨hv, hvup, hvdiag⟩ := hv
  have hHv : A v = lam • v := by
    have h := hvdiag H fun _ _ _ hab => Matrix.diagonal_apply_ne _ hab
    simpa only [H, A, lam, productDiagonalGrading, Matrix.diagonal_apply_eq] using h
  have hspan : Submodule.span ℂ {v} ≤ A.eigenspace lam :=
    (Submodule.span_singleton_le_iff_mem v _).mpr (Module.End.mem_eigenspace_iff.mpr hHv)
  have hcyc : cyclicLieSubmodule ξ v = ⊤ := by
    rcases hirr.2 (cyclicLieSubmodule ξ v) (fun X _ hx => cyclicLieSubmodule_stable ξ v X hx) with h | h
    · have hmem := mem_cyclicLieSubmodule ξ v
      rw [h, Submodule.mem_bot] at hmem
      exact (hv hmem).elim
    · exact h
  let e₀ := (Fintype.equivFin (Coord n)).symm
  let delta (u : Coord n) := c u.1 u.2.1 - c u.1 u.2.2
  let e := (Tuple.sort (delta ∘ e₀)).trans e₀
  let b := (glBasis ℂ n).reindex e.symm
  let grade := delta ∘ e
  have hgrade : Monotone grade := Tuple.monotone_sort (delta ∘ e₀)
  have hb (j : Fin (Fintype.card (Coord n))) :
      b j = unit ℂ n (e j).1 (e j).2.1 (e j).2.2 := by
    rw [show b j = glBasis ℂ n (e j) by simp [b], glBasis_apply]
  have hbracket (j : Fin (Fintype.card (Coord n))) : ⁅H, b j⁆ = (grade j : ℂ) • b j := by
    rw [hb]
    exact productDiagonalGrading_lie_unit c (e j).1 (e j).2.1 (e j).2.2
  have hline (j : Fin (Fintype.card (Coord n))) (hj : 0 ≤ grade j) :
      ξ (b j) v ∈ Submodule.span ℂ {v} := by
    rw [hb]
    rcases he : e j with ⟨i, p, q⟩
    have hgrade' : 0 ≤ c i p - c i q := by
      change 0 ≤ delta (e j) at hj
      rw [he] at hj
      exact hj
    by_cases hpq : p = q
    · subst q
      rw [hvdiag _ (fun j a b hab => unit_diagonal_entry i j p a b hab)]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · have hlt : c i q < c i p :=
        lt_of_le_of_ne (sub_nonneg.mp hgrade') (fun h => hpq ((hc i) h.symm))
      have hpos (j : I) (a b : Fin (n j)) (hab : c j a ≤ c j b) :
          unit ℂ n i p q j a b = 0 := by
        by_cases hji : j = i
        · subst j
          simp only [unit, Pi.single_eq_same, Matrix.single_apply, ite_eq_right_iff]
          rintro ⟨rfl, rfl⟩
          exact ((not_le_of_gt hlt) hab).elim
        · simp [unit, Pi.single_eq_of_ne hji]
      rw [hvup _ hpos]
      exact Submodule.zero_mem _
  constructor
  · apply le_antisymm _ hspan
    intro u hu
    exact mem_highestLine_of_mem_cyclicLieSubmodule ξ H lam hHv
      (Module.End.mem_eigenspace_iff.mp hu) (by rw [hcyc]; exact Submodule.mem_top)
      b grade hgrade hbracket hline
  · intro μ hμ
    let s : Set ℂ := {ν | ν.re ≤ lam.re}
    have hle (ν : ℂ) (hν : ν.re ≤ lam.re) : A.eigenspace ν ≤ ⨆ ν ∈ s, A.eigenspace ν :=
      le_iSup₂ (f := fun ν (_ : ν ∈ s) => A.eigenspace ν) ν (show ν ∈ s from hν)
    have hspan' : Submodule.span ℂ {v} ≤ ⨆ ν ∈ s, A.eigenspace ν :=
      hspan.trans (hle lam le_rfl)
    have hlow : (⨆ ν ∈ {ν : ℂ | ν.re < lam.re}, A.eigenspace ν) ≤ ⨆ ν ∈ s, A.eigenspace ν :=
      iSup₂_le fun ν hν => hle ν (show ν.re < lam.re from hν).le
    have htop : (⊤ : Submodule ℂ V) ≤ ⨆ ν ∈ s, A.eigenspace ν := by
      rw [← hcyc]
      exact (cyclicLieSubmodule_le_highestLine_sup ξ v H lam hHv b grade hgrade hbracket hline).trans
        (sup_le hspan' hlow)
    have hd := (Module.End.eigenspaces_iSupIndep A).disjoint_biSup
      (x := μ) (y := s) (show μ ∉ s from hμ.not_ge)
    apply le_antisymm _ bot_le
    intro u hu
    exact (Submodule.mem_bot ℂ).mpr ((Submodule.disjoint_def.mp hd) u hu (htop Submodule.mem_top))

end Langlands.Archimedean.Kostant
