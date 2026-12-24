import Langlands.Endoscopy.Weighted.AffineContact
import Langlands.Endoscopy.Weighted.DiagonalChart

/-! # A polynomial direction and the rank test on a diagonal chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalChart
open MvPolynomial
open scoped Classical

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

universe u r v w b c e
variable {K : Type u} [Field K] {σ : Type w} (D : DiagonalChart K σ) (n : ℕ)

theorem degree_equation (i : σ) : (D.equation n i).totalDegree ≤ n := by
  apply (totalDegree_sub _ _).trans
  refine max_le (totalDegree_X_pow _ _).le ((totalDegree_add _ _).trans (max_le ?_ ?_))
  · simp
  · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X_pow])

variable [Fintype σ]

/-- Product cutting out the union of the root-coordinate hyperplanes. -/
def branch (K : Type u) [Field K] (σ : Type w) [Fintype σ] : MvPolynomial (Option σ) K :=
  ∏ i, X (some i)

/-- A polynomial multiple of differentiation in the parameter, with all
root-coordinate denominators cleared. -/
def direction : Option σ → MvPolynomial (Option σ) K
  | none => branch K σ ^ (n - 1)
  | some i => C (D.b i) * X none ^ (n - 1) *
      (∏ j ∈ Finset.univ.erase i, X (some j)) ^ (n - 1)

theorem direction_relation (i : σ) :
    X (some i) ^ (n - 1) * D.direction n (some i) =
      C (D.b i) * X none ^ (n - 1) * D.direction n none := by
  rw [direction, direction, branch, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_pow]
  ring

private theorem prod_degree (S : Finset σ) :
    (∏ i ∈ S, (X (some i) : MvPolynomial (Option σ) K)).totalDegree ≤ Fintype.card σ := by
  apply (totalDegree_finsetProd _ _).trans
  simpa using Finset.card_le_univ S

theorem degree_branch : (branch K σ).totalDegree ≤ Fintype.card σ := prod_degree _

theorem degree_direction (i : Option σ) :
    (D.direction n i).totalDegree ≤ n + n * Fintype.card σ := by
  have he (S : Finset σ) :
      ((∏ j ∈ S, (X (some j) : MvPolynomial (Option σ) K)) ^ (n-1)).totalDegree ≤
        n * Fintype.card σ :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul (by omega) (prod_degree S))
  cases i with
  | none => exact (he Finset.univ).trans (Nat.le_add_left _ _)
  | some i =>
    apply (totalDegree_mul _ _).trans
    apply Nat.add_le_add _ (he _)
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, totalDegree_X_pow]
    omega

variable {k : Type r} [Field k] [Algebra k K] [Algebra.IsAlgebraic k K]
    {Ω : Type c} [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    {x : Option σ → Ω}

omit [Fintype σ] [Algebra k Ω] [IsScalarTower k K Ω] [Algebra.IsAlgebraic k K] in
theorem equation_zero_iff (i : σ) : aeval x (D.equation n i) = 0 ↔
    x (some i) ^ n = D.rhs n (x none) i := by
  simp [equation, sub_eq_zero, rhs]

variable [NeZero n]

omit [Fintype σ] in
theorem algebraic_coordinates (hx : ∀ i, aeval x (D.equation n i) = 0)
    {s : Set Ω} (ht : IsAlgebraic (Algebra.adjoin k s) (x none)) :
    ∀ i, IsAlgebraic (Algebra.adjoin k s) (x i) := by
  have hc (a : K) : IsAlgebraic (Algebra.adjoin k s) (algebraMap K Ω a) :=
    IsAlgebraic.extendScalars (algebraMap k (Algebra.adjoin k s)).injective
      ((Algebra.IsAlgebraic.isAlgebraic (R := k) a).algebraMap (A := Ω))
  rintro (_ | i)
  · exact ht
  apply IsAlgebraic.of_pow (NeZero.pos n)
  rw [(D.equation_zero_iff n i).mp (hx i), rhs]
  exact (hc _).add ((hc _).mul (ht.pow n))

theorem algebraic_branch (hb : ∀ i, D.b i ≠ 0) (hx : ∀ i, aeval x (D.equation n i) = 0)
    (hz : aeval x (branch K σ) = 0) :
    ∀ i, IsAlgebraic (Algebra.adjoin k (∅ : Set Ω)) (x i) := by
  apply D.algebraic_coordinates n hx
  apply IsAlgebraic.of_pow (NeZero.pos n)
  simp only [branch, map_prod, aeval_X, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, _, hi⟩ := hz
  have h := (D.equation_zero_iff n i).mp (hx i)
  rw [hi, zero_pow (NeZero.ne n), rhs, eq_comm, add_eq_zero_iff_neg_eq] at h
  have hne := (map_ne_zero_iff (algebraMap K Ω) (algebraMap K Ω).injective).mpr (hb i)
  have he : x none ^ n = algebraMap K Ω ((D.b i)⁻¹ * -D.a i) := by
    rw [map_mul, map_neg, map_inv₀, h, inv_mul_cancel_left₀ hne]
  rw [he]
  exact IsAlgebraic.extendScalars (algebraMap k (Algebra.adjoin k (∅ : Set Ω))).injective
    ((Algebra.IsAlgebraic.isAlgebraic (R := k) _).algebraMap (A := Ω))

/-- On a diagonal chart only independence of the original value rows remains to be tested. -/
theorem fullRank {τ : Type e} {ι : Type v} [Fintype τ] [Fintype ι]
    (A : AffineFamily τ (Option σ) ι K) (hb : ∀ i, D.b i ≠ 0)
    (hr : ∀ (L : Type b) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
      (y : Option σ → L), (∀ i, aeval y (D.equation n i) = 0) → y none ≠ 0 →
      LinearIndependent L (fun i j => aeval y (A.coeff i j))) :
    PolynomialJet.FullRank.{u,r,v,w,w,b,e} ((A.double none).jet (D.direction n))
      (fun i => rename Sum.inl (D.equation n i)) (rename Sum.inl (X none))
      (rename Sum.inl (branch K σ)) k := by
  apply A.fullRank_double
  intro L _ _ _ _ y hy ht
  rw [aeval_X] at ht
  refine ⟨hr L y hy ht, D.algebraic_branch n hb hy, fun h => ⟨?_, ?_⟩⟩
  · rw [direction, map_pow]
    exact pow_ne_zero _ h
  · apply D.algebraic_coordinates n hy
    exact isAlgebraic_algebraMap (⟨y none, Algebra.subset_adjoin (Set.mem_singleton _)⟩ :
      Algebra.adjoin k ({y none} : Set L))

end Langlands.Endoscopy.Weighted.DiagonalChart
