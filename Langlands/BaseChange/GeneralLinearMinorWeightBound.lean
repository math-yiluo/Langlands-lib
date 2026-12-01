import Langlands.BaseChange.GeneralLinearMinimalModulus
import Langlands.BaseChange.EllipticSchwartzOrbitalUniformBoundReduction
import Langlands.Representation.Jacquet.SlopeDiscriminant
import Langlands.GroupScheme.IntegralModel.GeneralLinearStandardPoints

/-! # The minor weight of `GL_n` is bounded by Harish-Chandra's spherical function `Ξ` -/

noncomputable section

open Matrix Finset

namespace Langlands.BaseChange

universe u

section SumIdentities

theorem sum_range_sum_range_sub (a : ℕ → ℝ) (n : ℕ) :
    ∑ c ∈ range n, ∑ i ∈ range c, (a i - a c) =
      ∑ k ∈ range n, ((n : ℝ) - 1 - 2 * k) * a k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      sum_range_succ _ n]
    have h : ∑ k ∈ range n, (((n + 1 : ℕ) : ℝ) - 1 - 2 * k) * a k =
        ∑ k ∈ range n, ((n : ℝ) - 1 - 2 * k) * a k + ∑ k ∈ range n, a k := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [h]
    push_cast
    ring

theorem sum_Ioo_sum_Ico (a : ℕ → ℝ) (n : ℕ) :
    ∑ d ∈ Ioo 0 n, ∑ k ∈ Ico (n - d) n, a k = ∑ k ∈ range n, (k : ℝ) * a k := by
  rw [sum_comm' (t' := range n) (s' := fun k => Ico (n - k) n)]
  · refine sum_congr rfl fun k hk => ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    congr 1
    have : k ≤ n := (mem_range.mp hk).le
    rw [Nat.sub_sub_self this]
  · intro d k
    simp only [mem_Ioo, mem_Ico, mem_range]
    omega

theorem sum_Ioo_natCast (n : ℕ) : ∑ d ∈ Ioo 0 n, (d : ℝ) = n * (n - 1) / 2 := by
  have h : ∑ d ∈ Ioo 0 n, (d : ℝ) = ∑ d ∈ range n, (d : ℝ) := by
    refine sum_subset (fun d hd => ?_) (fun d hd hd' => ?_)
    · simp only [mem_Ioo, mem_range] at hd ⊢
      exact hd.2
    · simp only [mem_Ioo, mem_range, not_and, not_lt] at hd hd'
      have : d = 0 := by omega
      simp [this]
  rw [h]
  clear h
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- The exponent identity behind `Ξ ≤ δ₀^{1/2}` on the upper triangular group: for real numbers
`a 0, …, a (n - 1)` with sum `D`,
`2 ∑_{0 < d < n} (d D / n - ∑_{n - d ≤ k < n} a k) = ∑_{c < n} ∑_{i < c} (a i - a c)`. -/
theorem two_mul_sum_Ioo_eq (a : ℕ → ℝ) (n : ℕ) :
    2 * ∑ d ∈ Ioo 0 n, ((d : ℝ) / n * ∑ k ∈ range n, a k - ∑ k ∈ Ico (n - d) n, a k) =
      ∑ c ∈ range n, ∑ i ∈ range c, (a i - a c) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  rw [sum_sub_distrib, sum_Ioo_sum_Ico, sum_range_sum_range_sub, ← sum_mul, ← sum_div,
    sum_Ioo_natCast]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have e1 : (n : ℝ) * (n - 1) / 2 / n = (n - 1) / 2 := by
    field_simp
  rw [e1, mul_sub, ← mul_assoc, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- The value at a sequence of positive reals `t 0, …, t (n - 1)` with product `D` of
`∏_{0 < d < n} D^{d/n} / ∏_{n - d ≤ k < n} t k`: it is the square root of
`∏_{c < n} ∏_{i < c} t i / t c`. -/
theorem prod_Ioo_rpow_div_prod_Ico_eq_sqrt (t : ℕ → ℝ) (ht : ∀ m, 0 < t m) (n : ℕ) :
    ∏ d ∈ Ioo 0 n, (∏ m ∈ range n, t m) ^ ((d : ℝ) / n) / ∏ m ∈ Ico (n - d) n, t m =
      Real.sqrt (∏ c ∈ range n, ∏ i ∈ range c, t i / t c) := by
  have key : ∀ a : ℕ → ℝ,
      ∏ d ∈ Ioo 0 n, (∏ m ∈ range n, Real.exp (a m)) ^ ((d : ℝ) / n) /
          ∏ m ∈ Ico (n - d) n, Real.exp (a m) =
        Real.sqrt (∏ c ∈ range n, ∏ i ∈ range c, Real.exp (a i) / Real.exp (a c)) := by
    intro a
    simp only [← Real.exp_sum, ← Real.exp_mul, ← Real.exp_sub]
    rw [← two_mul_sum_Ioo_eq, eq_comm,
      Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add,
      ← two_mul]
    congr 2
    exact sum_congr rfl fun d _ => by ring
  have h := key fun m => Real.log (t m)
  simp only [Real.exp_log (ht _)] at h
  exact h

end SumIdentities

section UpperTriangularMinors

variable {α R : Type*} [LinearOrder α] [CommRing R]

/-- A principal minor of an upper triangular matrix is the product of the corresponding
diagonal entries. -/
theorem minor_self_of_isUpperTriangular {d : ℕ} {A : Matrix α α R} (hA : A.IsUpperTriangular)
    (s : {s : Finset α // s.card = d}) :
    Archimedean.CompoundMinorProduct.minor A s s = ∏ k ∈ s.val, A k k := by
  rw [Archimedean.CompoundMinorProduct.minor]
  have hsub : (A.submatrix (s.val.orderEmbOfFin s.property)
      (s.val.orderEmbOfFin s.property)).IsUpperTriangular := fun i j hij =>
    hA ((s.val.orderEmbOfFin s.property).strictMono hij)
  rw [det_of_isUpperTriangular hsub]
  calc
    _ = ∏ i ∈ univ.map (s.val.orderEmbOfFin s.property).toEmbedding, A i i :=
      (prod_map _ _ _).symm
    _ = ∏ k ∈ s.val, A k k := by rw [map_orderEmbOfFin_univ]

/-- The `d` largest indices `n - d, …, n - 1` of `Fin n`, as a `d`-element subset. -/
def lastIndices (n d : ℕ) (hd : d ≤ n) : {s : Finset (Fin n) // s.card = d} :=
  ⟨(Ico (n - d) n).attachFin fun _ hm => (mem_Ico.mp hm).2, by
    rw [card_attachFin, Nat.card_Ico]
    omega⟩

theorem prod_lastIndices {M : Type*} [CommMonoid M] {n d : ℕ} (hd : d ≤ n) (f : ℕ → M) :
    ∏ k ∈ (lastIndices n d hd).val, f k = ∏ m ∈ Ico (n - d) n, f m := by
  conv_rhs => rw [← map_valEmbedding_attachFin (s := Ico (n - d) n)
    (fun _ hm => (mem_Ico.mp hm).2)]
  rw [prod_map]
  rfl

end UpperTriangularMinors

section Weights

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem diagonalEntry_coe (A : Matrix (Fin n) (Fin n) F) (k : Fin n) :
    diagonalEntry A k = A k k := by
  simp [diagonalEntry, k.isLt]

/-- For an upper triangular matrix, the product of the absolute values of the last `d` diagonal
entries is at most the largest `d × d` minor. -/
theorem prod_le_minorNorm_of_isUpperTriangular {A : Matrix (Fin n) (Fin n) F}
    (hA : A.IsUpperTriangular) {d : ℕ} (hd : d ≤ n) :
    ∏ m ∈ Ico (n - d) n, LocalField.residueNormalizedAbsoluteValue F (diagonalEntry A m) ≤
      minorNorm F n d A := by
  have h := le_minorNorm A (lastIndices n d hd) (lastIndices n d hd)
  rw [minor_self_of_isUpperTriangular hA, map_prod] at h
  rw [← prod_lastIndices hd]
  refine le_of_eq_of_le (prod_congr rfl fun k _ => ?_) h
  rw [diagonalEntry_coe]

end Weights

section RationalPoints

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open scoped _root_.CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
  Langlands.HarishChandraSchwartz

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

local notation "𝔾" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "𝔻" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))
local notation "iD" => GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)
local notation "eG" => GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F

variable [IsAffineHom (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom]
  [LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom]

omit [IsAffineHom (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom]
  [LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom] in
/-- The integral points of the standard integral model of `GL_n` have integral entries. -/
theorem entryNorm_le_one_of_mem_standardIntegralModel (k : rationalPoints 𝔾)
    (hk : k ∈ (GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin n)).integralPoints) :
    entryNorm F n ((eG k : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤ 1 := by
  obtain ⟨C, hC⟩ :=
    (GroupScheme.GeneralLinear.mem_standardIntegralModel_integralPoints_iff ↥𝒪[F] F k).mp hk
  refine entryNorm_le zero_le_one fun i j => ?_
  rw [GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv_apply, ← hC,
    Matrix.GeneralLinearGroup.map_apply]
  have h : ValuativeRel.valuation F
      (algebraMap ↥𝒪[F] F ((C : Matrix (Fin n) (Fin n) ↥𝒪[F]) i j)) ≤
      ValuativeRel.valuation F 1 := by
    rw [map_one]
    exact ((C : Matrix (Fin n) (Fin n) ↥𝒪[F]) i j).2
  exact (Jacquet.residueNormalizedAbsoluteValue_le_of_valuation_le h).trans
    (AbsoluteValue.map_one _).le

/-- On the minimal standard parabolic `P₀(F)` (the upper triangular group), the minor weight is
at most `δ₀^{1/2}`: the largest `d × d` minor of an upper triangular matrix is at least the
product of its last `d` diagonal entries, and the resulting bound equals `δ₀^{1/2}`. -/
theorem minorSphericalWeight_le_sqrt_rationalMinimalModulus (ν : cocharacterLattice 𝔻)
    (hν : StrictAnti (GroupScheme.GeneralLinear.cocharacterCoordEquiv (Fin n) F ν))
    (p : standardParabolicPoints iD ν ∅) :
    minorSphericalWeight F n (eG (p : rationalPoints 𝔾)) ≤
      ((NNReal.sqrt (rationalMinimalModulus iD ν p : ℝ≥0) : ℝ≥0) : ℝ) := by
  have hA := (mem_standardParabolicPoints_iff ν hν _).mp p.2
  set A : Matrix (Fin n) (Fin n) F :=
    ((eG (p : rationalPoints 𝔾) : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) with hAdef
  set t : ℕ → ℝ := fun m => LocalField.residueNormalizedAbsoluteValue F (diagonalEntry A m)
    with htdef
  have ht : ∀ m, 0 < t m := fun m => AbsoluteValue.pos _ (diagonalEntry_ne_zero hA m)
  have hdet : LocalField.residueNormalizedAbsoluteValue F A.det = ∏ m ∈ range n, t m := by
    rw [det_of_isUpperTriangular hA, map_prod, ← Fin.prod_univ_eq_prod_range]
    exact prod_congr rfl fun k _ =>
      (congrArg (LocalField.residueNormalizedAbsoluteValue F) (diagonalEntry_coe A k)).symm
  rw [Real.coe_sqrt, rationalMinimalModulus_apply ν hν p]
  refine le_of_le_of_eq ?_ (prod_Ioo_rpow_div_prod_Ico_eq_sqrt t ht n)
  rw [← hdet]
  refine prod_le_prod₀ (fun d _ => div_nonneg (by positivity) (minorNorm_nonneg _ _))
    fun d hd => ?_
  exact div_le_div_of_nonneg_left (by positivity) (prod_pos fun m _ => ht m)
    (prod_le_minorNorm_of_isUpperTriangular hA (mem_Ioo.mp hd).2.le)

/-- **The minor weight is dominated by Harish-Chandra's `Ξ`** on `GL_n(F)`: for a compact open
subgroup `K` of integral matrices with `G(F) = P₀(F) K`, `minorSphericalWeight ≤ Ξ`. Both sides
are left `K`-invariant, and at `k g = p k'` the minor weight equals its value at `p`, which is
at most `δ₀(p)^{1/2}`; averaging over `k ∈ K` gives `Ξ(g)`. -/
theorem minorSphericalWeight_le_rationalXi (ν : cocharacterLattice 𝔻)
    (hν : StrictAnti (GroupScheme.GeneralLinear.cocharacterCoordEquiv (Fin n) F ν))
    {K : Subgroup (rationalPoints 𝔾)} (hKo : IsOpen (K : Set (rationalPoints 𝔾)))
    (hKc : IsCompact (K : Set (rationalPoints 𝔾)))
    (hPK : IsIwasawaPair (standardParabolicPoints iD ν ∅) K)
    (hK : ∀ k ∈ K, entryNorm F n ((eG k : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤ 1)
    (g : rationalPoints 𝔾) :
    minorSphericalWeight F n (eG g) ≤ rationalXi hKc hPK g := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hδ := fun p hp => rationalMinimalModulus_eq_one iD ν hKo hKc p hp
  have hK' : ∀ k ∈ K, entryNorm F n
      (((eG k)⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤ 1 := fun k hk => by
    rw [← map_inv]
    exact hK _ (K.inv_mem hk)
  have hpt : ∀ k : K, minorSphericalWeight F n (eG g) ≤
      iwasawaWeight hPK (rationalMinimalModulus iD ν) ((k : rationalPoints 𝔾) * g) := by
    intro k
    obtain ⟨k', hk', hfac⟩ := exists_iwasawaFactor hPK ((k : rationalPoints 𝔾) * g)
    have e1 := (minorSphericalWeight_mul_of_entryNorm_le_one (eG k) (eG g) (hK k k.2)
      (hK' k k.2)).1
    have e2 := (minorSphericalWeight_mul_of_entryNorm_le_one (eG k')
      (eG (iwasawaFactor hPK ((k : rationalPoints 𝔾) * g) : rationalPoints 𝔾)) (hK k' hk')
      (hK' k' hk')).2
    rw [← e1, ← map_mul, hfac, map_mul, e2,
      iwasawaWeight_mul hδ (iwasawaFactor hPK ((k : rationalPoints 𝔾) * g)).2 hk']
    exact minorSphericalWeight_le_sqrt_rationalMinimalModulus ν hν _
  unfold rationalXi xi
  calc minorSphericalWeight F n (eG g)
      = ∫ _k : K, minorSphericalWeight F n (eG g) ∂normalizedHaar K := by simp
    _ ≤ _ := integral_mono (integrable_const _) (integrable_iwasawaWeight_mul hδ hKo g) hpt

end RationalPoints

end Langlands.BaseChange
