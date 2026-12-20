import Langlands.Endoscopy.CoTempered.SelectedApplication
import Langlands.Endoscopy.Classical.UnitaryParabolic

/-! # The three block orders for the standard-module diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders
open SelfDualBlocks GenericIntertwining
open scoped Classical Langlands.PadicField.CanonicalLocalField

universe u g
variable {n : ℕ} (b : Fin n → ℝ) (a : Fin n → ℤ)

/-- Signed rank in decreasing order, with no choice of representatives for ties. -/
def rank (x : ℝ) : ℤ :=
  ((Finset.univ.filter fun i => x < b i).card : ℤ) -
    (Finset.univ.filter fun i => -x < b i).card

theorem rank_neg (x : ℝ) : rank b (-x) = -rank b x := by
  simp only [rank, neg_neg, neg_sub]

theorem rank_bounds (x : ℝ) : -(n : ℤ) ≤ rank b x ∧ rank b x ≤ n := by
  have h (z : ℝ) : (Finset.univ.filter fun i => z < b i).card ≤ n := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun i => z < b i)
  have hx := h x
  have hy := h (-x)
  unfold rank
  omega

theorem rank_lt (i j : Fin n) (h : b j < b i) : rank b (b i) < rank b (b j) := by
  have sub {x y : ℝ} (e : y < x) : (Finset.univ.filter fun k => x < b k) ⊆
      Finset.univ.filter fun k => y < b k :=
    fun _ hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans (Finset.mem_filter.mp hk).2⟩
  have h₁ : (Finset.univ.filter fun k => b i < b k).card <
      (Finset.univ.filter fun k => b j < b k).card := by
    apply Finset.card_lt_card
    refine ⟨sub h, fun e => ?_⟩
    have hi := e (show i ∈ Finset.univ.filter fun k => b j < b k by simp [h])
    simp at hi
  have h₂ := Finset.card_le_card (sub (neg_lt_neg h))
  unfold rank
  omega

/-- The coarse order groups all coordinates of one exponent. -/
def coarse (i : Fin n) := rank b (b i)
/-- The fine source uses the wing label to break ties. -/
def sorted (i : Fin n) := 3 * coarse b i + a i
/-- The middle flag first groups by wing, then by decreasing exponent. -/
def middle (i : Fin n) := (2 * (n : ℤ) + 1) * a i + coarse b i
/-- The bottom flag reverses the order inside each wing. -/
def bottom (i : Fin n) := (2 * (n : ℤ) + 1) * a i - coarse b i

theorem coarse_le (i j : Fin n) : coarse b i ≤ coarse b j ↔ b j ≤ b i := by
  constructor
  · exact fun h => le_of_not_gt fun e => (rank_lt b j i e).not_ge h
  · intro h
    rcases h.eq_or_lt with e|e
    · simp only [coarse, e, le_refl]
    · exact (rank_lt b i j e).le

theorem coarse_mono (hb : Antitone b) : Monotone (coarse b) :=
  fun i j h => (coarse_le b i j).mpr (hb h)

theorem sorted_lt (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1) (i j : Fin n) :
    sorted b a i < sorted b a j ↔ b j < b i ∨ (b i = b j ∧ a i < a j) := by
  have hi := ha i
  have hj := ha j
  unfold sorted coarse
  rcases lt_trichotomy (b i) (b j) with h|h|h
  · have := rank_lt b j i h
    simp only [h.ne, h.not_gt, false_and, or_self, iff_false]
    omega
  · simp [h]
  · have := rank_lt b i j h
    simp only [h, true_or, iff_true]
    omega

private theorem apart (i j : Fin n) (h : a i < a j) :
    (2 * (n : ℤ) + 1) * a i + n < (2 * (n : ℤ) + 1) * a j - n := by
  have k := mul_le_mul_of_nonneg_left (show a i + 1 ≤ a j by omega)
    (show 0 ≤ 2 * (n : ℤ) + 1 by omega)
  rw [mul_add, mul_one] at k
  omega

theorem middle_lt (i j : Fin n) :
    middle b a i < middle b a j ↔ a i < a j ∨ (a i = a j ∧ b j < b i) := by
  have hi := rank_bounds b (b i)
  have hj := rank_bounds b (b j)
  unfold middle coarse
  rcases lt_trichotomy (a i) (a j) with h|h|h
  · have := apart a i j h
    simp only [h, true_or, iff_true]
    omega
  · simp only [h, lt_self_iff_false, true_and, false_or, add_lt_add_iff_left]
    exact lt_iff_lt_of_le_iff_le (coarse_le b j i)
  · have := apart a j i h
    simp only [h.not_gt, h.ne', false_and, or_self, iff_false]
    omega

theorem bottom_lt (i j : Fin n) :
    bottom b a i < bottom b a j ↔ a i < a j ∨ (a i = a j ∧ b i < b j) := by
  have hi := rank_bounds b (b i)
  have hj := rank_bounds b (b j)
  unfold bottom coarse
  rcases lt_trichotomy (a i) (a j) with h|h|h
  · have := apart a i j h
    simp only [h, true_or, iff_true]
    omega
  · simp only [h, lt_self_iff_false, true_and, false_or, sub_lt_sub_iff_left]
    exact lt_iff_lt_of_le_iff_le (coarse_le b i j)
  · have := apart a j i h
    simp only [h.not_gt, h.ne', false_and, or_self, iff_false]
    omega

/-- Precisely the cross-wing inversions, always at a strictly positive difference. -/
theorem reorder_inversion (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1) (i j : Fin n) :
    sorted b a i < sorted b a j ∧ middle b a j < middle b a i ↔
      b j < b i ∧ a j < a i := by
  rw [sorted_lt b a ha, middle_lt]
  constructor
  · rintro ⟨h|⟨e,h⟩, k|⟨d,k⟩⟩
    · exact ⟨h,k⟩
    · exact (h.not_ge k.le).elim
    · exact (h.not_ge k.le).elim
    · exact (k.ne e).elim
  · exact fun h => ⟨Or.inl h.1, Or.inl h.2⟩

/-- The long step crosses only pairs inside a single wing. -/
theorem long_inversion (i j : Fin n) :
    middle b a i < middle b a j ∧ bottom b a j < bottom b a i ↔
      b j < b i ∧ a i = a j := by
  rw [middle_lt, bottom_lt]
  constructor
  · rintro ⟨h|⟨e,h⟩, k|⟨d,k⟩⟩
    · exact (h.not_ge k.le).elim
    · exact (h.ne d.symm).elim
    · exact (k.ne e.symm).elim
    · exact ⟨h,e⟩
  · exact fun h => ⟨Or.inr ⟨h.2,h.1⟩, Or.inr ⟨h.2.symm,h.1⟩⟩

theorem dual (i j : Fin n) (hb : b j = -b i) (ha : a j = -a i) :
    coarse b j = -coarse b i ∧ sorted b a j = -sorted b a i ∧
    middle b a j = -middle b a i ∧ bottom b a j = -bottom b a i := by
  simp [sorted, middle, bottom, coarse, hb, ha, rank_neg, sub_eq_add_neg, add_comm]

section Transport
variable {R : Type u} [Field R] {s t : Fin n → ℤ} {A : GeneralLinear n R}

/-- Matching label blocks allow arbitrary invertible changes within a block. -/
def Matches (s t : Fin n → ℤ) (A : GeneralLinear n R) : Prop :=
  ∀ i j, A.val i j ≠ 0 → t i = s j

private theorem entries (h : Matches s t A) (h' : Matches t s A⁻¹)
    {X Y : Matrix (Fin n) (Fin n) R} {i j : Fin n}
    (e : ∀ k l, s k = t i → s l = t j → X k l = Y k l) :
    (A.val * X * (A⁻¹).val) i j = (A.val * Y * (A⁻¹).val) i j := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : A.val i k = 0
  · simp [hk]
  by_cases hl : (A⁻¹).val l j = 0
  · simp [hl]
  rw [e k l (h i k hk).symm (h' l j hl)]

theorem transport (h : Matches s t A) (h' : Matches t s A⁻¹) {X : GeneralLinear n R}
    (hx : IsUpper s X.val ∧ IsUnitDiagonal s X.val) :
    IsUpper t (A * X * A⁻¹).val ∧ IsUnitDiagonal t (A * X * A⁻¹).val := by
  simp only [Units.val_mul]
  constructor
  · intro i j hij
    rw [entries h h' (Y := 0) (fun k l hk hl => hx.1 k l (by omega))]
    simp
  · intro i j hij
    rw [entries h h' (Y := 1) (fun k l hk hl => hx.2 k l (by omega)), Matrix.mul_one,
      Units.mul_inv]

theorem transport_iff (h : Matches s t A) (h' : Matches t s A⁻¹) (X : GeneralLinear n R) :
    IsUpper t (A * X * A⁻¹).val ∧ IsUnitDiagonal t (A * X * A⁻¹).val ↔
      IsUpper s X.val ∧ IsUnitDiagonal s X.val := by
  refine ⟨fun hx => ?_, transport h h'⟩
  simpa only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel_right,
    inv_mul_cancel_right] using transport h' (by rw [inv_inv]; exact h) hx

end Transport

section Cell
variable {R : Type u} [Field R]

theorem formCell (hb : Antitone b) {J : GeneralLinear n R}
    {H C : Subgroup (GeneralLinear n R)}
    (pair : ∀ i j, J.val i j ≠ 0 → b j = -b i)
    (pair' : ∀ i j, (J⁻¹).val i j ≠ 0 → b j = -b i)
    (fixed : ∀ g, g ∈ H ↔ SelfDualBlocks.twist J g = g ∧ g ∈ C)
    (upper : (shape (coarse b)).unipotentSubgroup R ≤ C)
    (lower : (shape (coarse b)).oppositeUnipotentSubgroup R ≤ C) :
    CellCriteria.FactorClosed H ((shape (coarse b)).parabolic R)
      ((shape (coarse b)).oppositeUnipotentSubgroup R) := by
  have rev : IsReversing (coarse b) J := by
    constructor
    · intro i j h
      rw [coarse, pair i j h, rank_neg, coarse]
    · intro i j h
      rw [coarse, pair' i j h, rank_neg, coarse]
  exact IsFormGroup.factorClosed_cell (J := J) (C := C)
    ⟨coarse_mono b hb, rev, fixed, upper, lower⟩

theorem unitaryCell {F : Type*} [Field F] [Algebra F R] (σ : R ≃ₐ[F] R) (hσ : σ * σ = 1)
    (hb : Antitone b) (hr : ∀ i, b i.rev = -b i) :
    CellCriteria.FactorClosed (QuasiSplitUnitary.groupOf σ n) ((shape (coarse b)).parabolic R)
      ((shape (coarse b)).oppositeUnipotentSubgroup R) :=
  QuasiSplitUnitary.fixedCellFactors σ hσ (coarse_mono b hb)
    (fun i => by rw [coarse, hr, rank_neg, coarse])

end Cell

section Flags
variable {G : Type g} [Group G] [TopologicalSpace G] {D E : Parabolic G}
  {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p}

/-- Read the target in its own ordered basis. The matrix `A` includes both
changes of basis and the action of the chosen representative. -/
theorem flags (w : Lift D E) (Q B : Subgroup G)
    (ρ ρ₁ : G →* GeneralLinear n K.Carrier) (A : GeneralLinear n K.Carrier)
    (t : Fin n → ℤ) (closed : _root_.Topology.IsClosedEmbedding ρ)
    (hb : Antitone b) (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1)
    (hs : Monotone (sorted b a)) (ht : Monotone t)
    (cell : CellCriteria.FactorClosed ρ.range ((shape (coarse b)).parabolic K.Carrier)
      ((shape (coarse b)).oppositeUnipotentSubgroup K.Carrier))
    (par : Q = ((shape (coarse b)).parabolic K.Carrier).comap ρ)
    (opp : B = ((shape (coarse b)).oppositeUnipotentSubgroup K.Carrier).comap ρ)
    (src : D.N = ((shape (sorted b a)).unipotentSubgroup K.Carrier).comap ρ)
    (tgt : E.N = ((shape t).unipotentSubgroup K.Carrier).comap ρ₁)
    (coord : ∀ x, ρ₁ (w.rep * x * w.rep⁻¹) = A * ρ x * A⁻¹)
    (lift : Matches (middle b a) t A) (inv : Matches t (middle b a) A⁻¹) :
    ReorderingFlags.{u,g} w Q B := by
  refine ⟨p, inferInstance, K, n, ρ, coarse b, sorted b a, middle b a, b, a, closed,
    coarse_mono b hb, fun i j => (coarse_le b i j).mp, fun i j => (sorted_lt b a ha i j).mpr,
    ?_, cell, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact ((middle_lt b a i j).mp hij).imp_right And.right
  · intro x
    rw [par, Subgroup.mem_comap]
  · intro x
    rw [opp, Subgroup.mem_comap]
  · intro x
    rw [src, Subgroup.mem_comap, mem_unipotentSubgroup_iff K.Carrier hs]
  · intro x
    rw [tgt, Subgroup.mem_comap, coord, mem_unipotentSubgroup_iff K.Carrier ht]
    exact transport_iff lift inv _

end Flags
end Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders
