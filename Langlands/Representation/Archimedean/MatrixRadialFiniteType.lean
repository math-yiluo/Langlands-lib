import Langlands.Algebra.MvPolynomialLeadingFinite
import Langlands.Representation.Archimedean.MatrixRadialPolynomialSymbol
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! # Finite fibers of the matrix radial symbols -/

noncomputable section

open Finset MvPolynomial
open Langlands.Algebra.MvPolynomialLeadingFinite

namespace Langlands.Archimedean

variable {k : Type*} [Field k] {n : ℕ}

local notation "YPoly" => MvPolynomial (Fin n) k
local notation "q" => (fun j : Fin n => matrixRadialPolynomialSymbol (n := n) k (Fin.val j + 1))

/-- The ideal imposing given scalar eigenvalues for the first `n` matrix radial symbols. -/
def matrixRadialEigenIdeal (c : Fin n → k) : Ideal YPoly :=
  Ideal.span (Set.range fun j => q j - C (c j))

private theorem finite_over_radialSymbols [CharZero k] :
    Module.Finite (Algebra.adjoin k (Set.range q)) YPoly := by
  let t (j : Fin n) : YPoly := ∑ i : Fin n, X i ^ (j.val + 1)
  let B := Algebra.adjoin k (Set.range t)
  have hB (m : ℕ) (hm₁ : 1 ≤ m) (hm₂ : m ≤ Fintype.card (Fin n)) :
      ∑ i : Fin n, (X i : YPoly) ^ m ∈ B := by
    have hn : m ≤ n := by simpa using hm₂
    let j : Fin n := ⟨m - 1, by omega⟩
    have hj : j.val + 1 = m := by dsimp [j]; omega
    apply Algebra.subset_adjoin
    exact ⟨j, by simp only [t, hj]⟩
  have hfin := Algebra.finite_adjoin_of_finite_of_isIntegral (R := B)
    (Set.finite_range (X : Fin n → YPoly)) (by
      rintro _ ⟨i, rfl⟩
      exact isIntegral_of_powerSums X B hB i)
  have htop : Algebra.adjoin B (Set.range (X : Fin n → YPoly)) = ⊤ := by
    have hle : Algebra.adjoin k (Set.range (X : Fin n → YPoly)) ≤
        (Algebra.adjoin B (Set.range (X : Fin n → YPoly))).restrictScalars k := by
      apply Algebra.adjoin_le
      intro x hx
      change x ∈ Algebra.adjoin B (Set.range (X : Fin n → YPoly))
      exact Algebra.subset_adjoin (R := B) hx
    rw [adjoin_range_X] at hle
    exact top_unique fun x _ => hle (show x ∈ (⊤ : Subalgebra k YPoly) by trivial)
  rw [htop] at hfin
  let _ : Module.Finite B (⊤ : Subalgebra B YPoly) := hfin
  refine moduleFinite_of_leading q t (fun j => j.val + 1) ?_ ?_ ?_ _
    (fun j => Algebra.subset_adjoin (Set.mem_range_self j))
  · intro j
    apply IsHomogeneous.sum
    exact fun i _ => isHomogeneous_X_pow i _
  · intro j e he
    exact Nat.lt_succ_of_le ((le_totalDegree he).trans (matrixRadialPolynomialSymbol_topDegree k j.val))
  · exact Module.Finite.equiv Subalgebra.topEquiv.toLinearEquiv

/-- Over a characteristic-zero field, every scalar fiber of the first `n` spectral symbols
is finite over the ground field. -/
def MatrixRadialFiniteTypeStatement [CharZero k] : Prop :=
  ∀ c : Fin n → k, Module.Finite k (YPoly ⧸ matrixRadialEigenIdeal c)

theorem matrixRadialFiniteType [CharZero k] : MatrixRadialFiniteTypeStatement (n := n) (k := k) := by
  intro c
  let A := Algebra.adjoin k (Set.range q)
  let I := matrixRadialEigenIdeal c
  let Q := YPoly ⧸ I
  let π := Ideal.Quotient.mkₐ k I
  have hscalar (a : A) : ∃ d : k, algebraMap k Q d = π (a : YPoly) := by
    have hA : A ≤ (⊥ : Subalgebra k Q).comap π := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      have h := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr
        (Ideal.subset_span (Set.mem_range_self (f := fun j => q j - C (c j)) j))
      change π (q j - C (c j)) = 0 at h
      rw [map_sub] at h
      exact Algebra.mem_bot.mpr ⟨c j, (sub_eq_zero.mp h).symm⟩
    exact Algebra.mem_bot.mp (hA a.property)
  obtain ⟨G, hG⟩ := (finite_over_radialSymbols (k := k) (n := n)).fg_top
  let T : Submodule k Q := Submodule.span k (π '' (G : Set YPoly))
  have hT (p : YPoly) (hp : p ∈ Submodule.span A (G : Set YPoly)) : π p ∈ T := by
    induction hp using Submodule.span_induction with
    | mem p hp => exact Submodule.subset_span ⟨p, hp, rfl⟩
    | zero => rw [map_zero]; exact T.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
    | smul a x _ hx =>
      obtain ⟨d, hd⟩ := hscalar a
      change π ((a : YPoly) * x) ∈ T
      rw [map_mul, ← hd, ← Algebra.smul_def]
      exact T.smul_mem d hx
  have htop : T = ⊤ := by
    refine top_unique fun y _ => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I y
    exact hT p (by rw [hG]; trivial)
  exact ⟨htop ▸ Submodule.fg_span (G.finite_toSet.image π)⟩

/-- Each coordinate satisfies a monic polynomial modulo the spectral eigenvalue equations. -/
theorem matrixRadialCoordinate_annihilator [CharZero k] (c : Fin n → k) (i : Fin n) :
    ∃ p : Polynomial k, p.Monic ∧ Polynomial.aeval (X i) p ∈ matrixRadialEigenIdeal c := by
  let I := matrixRadialEigenIdeal c
  let π := Ideal.Quotient.mkₐ k I
  let _ : Module.Finite k (YPoly ⧸ I) := matrixRadialFiniteType c
  obtain ⟨p, hm, hp⟩ := IsIntegral.of_finite (R := k) (π (X i))
  change Polynomial.aeval (π (X i)) p = 0 at hp
  rw [Polynomial.aeval_algHom_apply] at hp
  exact ⟨p, hm, Ideal.Quotient.eq_zero_iff_mem.mp hp⟩

end Langlands.Archimedean
