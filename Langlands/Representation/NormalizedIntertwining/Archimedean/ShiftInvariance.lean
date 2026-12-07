import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonRefinementScalars
import Langlands.Representation.NormalizedIntertwining.Archimedean.ExponentWeightCalculus
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.EntireDensity
import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics
import Langlands.Representation.Archimedean.RealLeviChartIntegralStatement
import Langlands.Group.GL.BlockUnipotentCoordinates
import Langlands.Group.GL.TriangularParabolic
import Langlands.Group.GL.InversionRoots

/-!
# Shift invariance of the adjacent archimedean intertwining operators

For an adjacent transposition `τ = (i j)`, `j = i + 1`, the intertwining integral
`M(τ, π, s)` read in the compact picture depends on `s` only through `s_i - s_j`: shifting `s`
by `u` with `u_i = u_j` does not change it. The proof compares the Gram-determinant weights
`exponentWeight` of the module `Archimedean.CompactWeights` along the integrand. See the
paired Markdown.
-/

noncomputable section

open scoped Matrix ComplexConjugate

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.HarmonicAnalysis Langlands.LocalFactor.Archimedean
  MeasureTheory

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} (B : BlockShape N)

/-! ### Tail Gram determinants -/

/-- The padding in `tailGram`: the entries of `X` on the coordinates of the blocks with index
at least `r`, and the identity elsewhere. -/
def tailPadding (r : ℕ) (X : Matrix (Fin N) (Fin N) F) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun a b =>
    if r ≤ (B.coordinateBlock a).val ∧ r ≤ (B.coordinateBlock b).val then X a b
    else (1 : Matrix (Fin N) (Fin N) F) a b

theorem tailGram_eq_det_tailPadding (r : ℕ) (g : GeneralLinear N F) :
    tailGram B r g = (tailPadding B r (g.val * g.valᴴ)).det :=
  rfl

/-- The exponent weight in terms of tail Gram determinants. -/
theorem exponentWeight_eq_tailGram (d : Fin B.length → ℂ) (g : GeneralLinear N F) :
    exponentWeight B d g = Complex.exp (∑ l, ((((Module.finrank ℝ F : ℝ) / 2) *
      (Real.log (RCLike.re (tailGram B l.val g)) -
        Real.log (RCLike.re (tailGram B (l.val + 1) g))) : ℝ) : ℂ) * d l) :=
  rfl

/-- `h` does not carry the coordinates of the blocks `≥ r` into earlier ones: its rows in
the blocks `≥ r` vanish outside the columns of those blocks. -/
def IsTailTriangular (r : ℕ) (h : Matrix (Fin N) (Fin N) F) : Prop :=
  ∀ a b, r ≤ (B.coordinateBlock a).val → ¬ r ≤ (B.coordinateBlock b).val → h a b = 0

theorem tailPadding_one (r : ℕ) : tailPadding B r (1 : Matrix (Fin N) (Fin N) F) = 1 := by
  ext a b
  simp [tailPadding]

theorem tailPadding_conjTranspose (r : ℕ) (X : Matrix (Fin N) (Fin N) F) :
    tailPadding B r Xᴴ = (tailPadding B r X)ᴴ := by
  ext a b
  by_cases ha : r ≤ (B.coordinateBlock a).val <;> by_cases hb : r ≤ (B.coordinateBlock b).val <;>
    simp [tailPadding, ha, hb, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

theorem tailPadding_mul {r : ℕ} {h : Matrix (Fin N) (Fin N) F} (hh : IsTailTriangular B r h)
    (X : Matrix (Fin N) (Fin N) F) :
    tailPadding B r (h * X) = tailPadding B r h * tailPadding B r X := by
  ext a b
  by_cases ha : r ≤ (B.coordinateBlock a).val
  · by_cases hb : r ≤ (B.coordinateBlock b).val
    · simp only [tailPadding, Matrix.of_apply, ha, hb, and_self, ite_true, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : r ≤ (B.coordinateBlock k).val
      · simp [hk]
      · have hne : k ≠ b := by
          rintro rfl
          exact hk hb
        simp [hk, hh a k ha hk, Matrix.one_apply, hne]
    · have hcol : ∀ k, tailPadding B r X k b = (1 : Matrix (Fin N) (Fin N) F) k b := by
        intro k
        simp [tailPadding, hb]
      rw [Matrix.mul_apply]
      simp only [hcol]
      rw [← Matrix.mul_apply, Matrix.mul_one]
      simp [tailPadding, hb]
  · have hrow : ∀ k, tailPadding B r h a k = (1 : Matrix (Fin N) (Fin N) F) a k := by
      intro k
      simp [tailPadding, ha]
    rw [Matrix.mul_apply]
    simp only [hrow]
    rw [← Matrix.mul_apply, Matrix.one_mul]
    simp [tailPadding, ha]

theorem tailGram_mul_of_isTailTriangular {r : ℕ} {h : GeneralLinear N F}
    (hh : IsTailTriangular B r h.val) (g : GeneralLinear N F) :
    tailGram B r (h * g) =
      (RCLike.normSq (tailPadding B r h.val).det : F) * tailGram B r g := by
  have hpad : tailPadding B r (g.val * g.valᴴ * h.valᴴ) =
      tailPadding B r (g.val * g.valᴴ) * (tailPadding B r h.val)ᴴ := by
    simpa only [← tailPadding_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose (tailPadding_mul B hh ((g.val * g.valᴴ)ᴴ))
  rw [tailGram_eq_det_tailPadding, tailGram_eq_det_tailPadding]
  rw [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, tailPadding_mul B hh,
    ← Matrix.mul_assoc g.val, hpad, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  rw [← mul_assoc, mul_right_comm, RCLike.star_def, RCLike.mul_conj, RCLike.normSq_eq_def',
    RCLike.ofReal_pow]

theorem normSq_det_tailPadding_of_unitary {r : ℕ} {h : Matrix (Fin N) (Fin N) F}
    (hh : IsTailTriangular B r h) (hu : h * hᴴ = 1) :
    RCLike.normSq (tailPadding B r h).det = 1 := by
  have h1 : tailPadding B r h * (tailPadding B r h)ᴴ = 1 := by
    rw [← tailPadding_conjTranspose, ← tailPadding_mul B hh, hu, tailPadding_one]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, RCLike.star_def,
    RCLike.mul_conj] at h2
  rw [RCLike.normSq_eq_def']
  have h3 : ((‖(tailPadding B r h).det‖ ^ 2 : ℝ) : F) = 1 := by
    rw [RCLike.ofReal_pow]
    exact h2
  exact_mod_cast h3

theorem isTailTriangular_of_upper {h : Matrix (Fin N) (Fin N) F}
    (hlow : ∀ a b, b < a → h a b = 0) (r : ℕ) : IsTailTriangular B r h := by
  intro a b ha hb
  exact hlow a b (lt_of_coordinateBlock_lt B (Fin.lt_def.mpr (by omega)))

theorem det_tailPadding_of_upper {h : Matrix (Fin N) (Fin N) F}
    (hlow : ∀ a b, b < a → h a b = 0) (hdiag : ∀ a, h a a = 1) (r : ℕ) :
    (tailPadding B r h).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun a _ => ?_
    by_cases ha : r ≤ (B.coordinateBlock a).val <;> simp [tailPadding, ha, hdiag]
  · intro a b hab
    simp only [tailPadding, Matrix.of_apply]
    split_ifs
    · exact hlow a b hab
    · exact Matrix.one_apply_ne (ne_of_gt hab)

/-- A block unipotent matrix is upper unitriangular. -/
theorem radicalMatrix_apply_of_lt (C : BlockShape N) (X : C.RadicalCoordinates F) {a b : Fin N}
    (hab : b < a) : (C.radicalMatrix F X : Matrix (Fin N) (Fin N) F) a b = 0 := by
  obtain ⟨⟨i, x⟩, rfl⟩ := C.indexEquiv.surjective a
  obtain ⟨⟨j, y⟩, rfl⟩ := C.indexEquiv.surjective b
  change C.radicalMatrix F X (C.index i x) (C.index j y) = 0
  rcases lt_trichotomy j i with hji | hji | hij
  · exact C.radicalMatrix_apply_lower F X hji x y
  · subst hji
    have hxy : x ≠ y := by
      rintro rfl
      exact lt_irrefl _ hab
    rw [C.radicalMatrix_apply_same F X j x y]
    simp [hxy]
  · exact absurd hab (not_lt.mpr (C.index_lt_index_of_block_lt hij x y).le)

theorem radicalMatrix_apply_self (C : BlockShape N) (X : C.RadicalCoordinates F) (a : Fin N) :
    (C.radicalMatrix F X : Matrix (Fin N) (Fin N) F) a a = 1 := by
  obtain ⟨⟨i, x⟩, rfl⟩ := C.indexEquiv.surjective a
  change C.radicalMatrix F X (C.index i x) (C.index i x) = 1
  rw [C.radicalMatrix_apply_same F X i x x]
  simp

/-! ### Block positions of an adjacent transposition -/

/-- The first coordinate of the block `r`. -/
def blockStart (r : ℕ) : ℕ :=
  Langlands.Archimedean.RealLeviChart.start B.size r

theorem val_indexEquiv' (l : Fin B.length) (x : Fin (B.size l)) :
    (B.indexEquiv ⟨l, x⟩ : ℕ) = blockStart B l + x :=
  Langlands.Archimedean.RealLeviChart.val_pos B.size l x

theorem blockStart_mono {r r' : ℕ} (h : r ≤ r') : blockStart B r ≤ blockStart B r' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem blockStart_succ (l : Fin B.length) :
    blockStart B (l.val + 1) = blockStart B l + B.size l := by
  have hl : (if h : l.val < B.length then B.size ⟨l.val, h⟩ else 0) = B.size l := by
    split_ifs with h
    · rfl
    · exact absurd l.2 h
  rw [blockStart, Langlands.Archimedean.RealLeviChart.start, Finset.sum_range_succ, hl]
  rfl

theorem le_coordinateBlock_iff (r : ℕ) (a : Fin N) :
    r ≤ (B.coordinateBlock a).val ↔ blockStart B r ≤ a.val := by
  obtain ⟨⟨l, x⟩, rfl⟩ := B.indexEquiv.surjective a
  simp only [BlockShape.coordinateBlock, Equiv.symm_apply_apply, val_indexEquiv']
  constructor
  · intro h
    exact (blockStart_mono B h).trans (Nat.le_add_right _ _)
  · intro h
    by_contra hlt
    have h1 : blockStart B (l.val + 1) ≤ blockStart B r := blockStart_mono B (by omega)
    rw [blockStart_succ] at h1
    have := x.2
    omega

variable {B}

theorem swap_inv_eq {i j : Fin B.length} : (Equiv.swap i j)⁻¹ = Equiv.swap i j :=
  Equiv.swap_inv i j

theorem le_swap_iff {i j : Fin B.length} (hij : j.val = i.val + 1) {r : ℕ} (hr : r ≠ j.val)
    (l : Fin B.length) : r ≤ (Equiv.swap i j l).val ↔ r ≤ l.val := by
  rcases eq_or_ne l i with rfl | hli
  · rw [Equiv.swap_apply_left]
    constructor <;> intro h <;> omega
  rcases eq_or_ne l j with rfl | hlj
  · rw [Equiv.swap_apply_right]
    constructor <;> intro h <;> omega
  rw [Equiv.swap_apply_of_ne_of_ne hli hlj]

theorem blockStart_permutedShape_swap {i j : Fin B.length} (hij : j.val = i.val + 1) {r : ℕ}
    (hr : r ≠ j.val) :
    blockStart (permutedShape B (Equiv.swap i j)) r = blockStart B r := by
  have hsize : ∀ l : Fin B.length,
      (permutedShape B (Equiv.swap i j)).size l = B.size (Equiv.swap i j l) := by
    intro l
    change B.size ((Equiv.swap i j)⁻¹ l) = _
    rw [swap_inv_eq]
  have hterm : ∀ k, k ≠ i.val → k ≠ j.val →
      (if h : k < (permutedShape B (Equiv.swap i j)).length then
        (permutedShape B (Equiv.swap i j)).size ⟨k, h⟩ else 0) =
      (if h : k < B.length then B.size ⟨k, h⟩ else 0) := by
    intro k hki hkj
    change (if h : k < B.length then (permutedShape B (Equiv.swap i j)).size ⟨k, h⟩ else 0) = _
    split_ifs with h
    · rw [hsize, Equiv.swap_apply_of_ne_of_ne (fun e => hki (congrArg Fin.val e))
        (fun e => hkj (congrArg Fin.val e))]
    · rfl
  rcases le_or_gt r i.val with hri | hir
  · unfold blockStart Langlands.Archimedean.RealLeviChart.start
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    exact hterm k (by omega) (by omega)
  · have hjr : j.val + 1 ≤ r := by omega
    induction r, hjr using Nat.le_induction with
    | base =>
      have hi : blockStart (permutedShape B (Equiv.swap i j)) i.val = blockStart B i.val := by
        unfold blockStart Langlands.Archimedean.RealLeviChart.start
        refine Finset.sum_congr rfl fun k hk => ?_
        have := Finset.mem_range.mp hk
        exact hterm k (by omega) (by omega)
      have e1 := blockStart_succ (permutedShape B (Equiv.swap i j)) i
      have e2 := blockStart_succ (permutedShape B (Equiv.swap i j)) j
      have e3 := blockStart_succ B i
      have e4 := blockStart_succ B j
      rw [← hij] at e1 e3
      have s1 : (permutedShape B (Equiv.swap i j)).size i = B.size j := by
        rw [hsize, Equiv.swap_apply_left]
      have s2 : (permutedShape B (Equiv.swap i j)).size j = B.size i := by
        rw [hsize, Equiv.swap_apply_right]
      change blockStart (permutedShape B (Equiv.swap i j)) (j.val + 1) = _
      omega
    | succ r hr' ih =>
      have hrlen := ih (by omega) (by omega)
      unfold blockStart Langlands.Archimedean.RealLeviChart.start at hrlen ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hrlen, hterm r (by omega) (by omega)]

/-- For `r ≠ j`, the blocks `≥ r` of `B` and of `τB` cover the same coordinates. -/
theorem le_coordinateBlock_permutedShape_swap_iff {i j : Fin B.length} (hij : j.val = i.val + 1)
    {r : ℕ} (hr : r ≠ j.val) (a : Fin N) :
    r ≤ ((permutedShape B (Equiv.swap i j)).coordinateBlock a).val ↔
      r ≤ (B.coordinateBlock a).val := by
  rw [le_coordinateBlock_iff, le_coordinateBlock_iff, blockStart_permutedShape_swap hij hr]

theorem tailGram_permutedShape_swap {i j : Fin B.length} (hij : j.val = i.val + 1)
    {r : ℕ} (hr : r ≠ j.val) (g : GeneralLinear N F) :
    tailGram (permutedShape B (Equiv.swap i j)) r g = tailGram B r g := by
  rw [tailGram_eq_det_tailPadding, tailGram_eq_det_tailPadding]
  congr 1
  ext a b
  simp only [tailPadding, Matrix.of_apply, le_coordinateBlock_permutedShape_swap_iff hij hr]

/-- A weighted sum of consecutive differences of `L` does not see the value `L j` when the
weights at `i` and `j = i + 1` agree. -/
theorem sum_differences_congr {i j : Fin B.length} (hij : j.val = i.val + 1) (c : ℝ)
    {L L' : ℕ → ℝ} (hL : ∀ r, r ≠ j.val → L r = L' r) {d : Fin B.length → ℂ}
    (hd : d i = d j) :
    ∑ l : Fin B.length, ((c * (L l.val - L (l.val + 1)) : ℝ) : ℂ) * d l =
      ∑ l : Fin B.length, ((c * (L' l.val - L' (l.val + 1)) : ℝ) : ℂ) * d l := by
  set D : ℂ := ((c * (L j.val - L' j.val) : ℝ) : ℂ) with hD
  have hji : j ≠ i := fun e => by
    rw [e] at hij
    omega
  have key : ∀ l : Fin B.length, ((c * (L l.val - L (l.val + 1)) : ℝ) : ℂ) * d l =
      ((c * (L' l.val - L' (l.val + 1)) : ℝ) : ℂ) * d l +
        ((if l = j then D * d j else 0) - (if l = i then D * d i else 0)) := by
    intro l
    rcases eq_or_ne l j with rfl | hlj
    · simp only [hji, ↓reduceIte, hD, hL (l.val + 1) (by omega)]
      push_cast
      ring
    rcases eq_or_ne l i with rfl | hli
    · rw [show l.val + 1 = j.val from hij.symm]
      simp only [hlj, ↓reduceIte, hD, hL l.val (fun e => hlj (Fin.ext e))]
      push_cast
      ring
    · have h1 : l.val ≠ j.val := fun e => hlj (Fin.ext e)
      have h2 : l.val + 1 ≠ j.val := fun e => hli (Fin.ext (by omega))
      simp only [hlj, hli, ↓reduceIte, hL l.val h1, hL (l.val + 1) h2]
      ring
  rw [Finset.sum_congr rfl fun l _ => key l]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hd]

theorem exponentWeight_congr_of_tailGram {i j : Fin B.length} (hij : j.val = i.val + 1)
    {d : Fin B.length → ℂ} (hd : d i = d j) {g g' : GeneralLinear N F}
    (h : ∀ r, r ≠ j.val → tailGram B r g = tailGram B r g') :
    exponentWeight B d g = exponentWeight B d g' := by
  rw [exponentWeight_eq_tailGram, exponentWeight_eq_tailGram]
  congr 1
  exact sum_differences_congr hij _ (L := fun r => Real.log (RCLike.re (tailGram B r g)))
    (L' := fun r => Real.log (RCLike.re (tailGram B r g'))) (fun r hr => by simp only [h r hr])
    hd

theorem permutedParameter_swap_eq {i j : Fin B.length} {d : Fin B.length → ℂ}
    (hd : d i = d j) : permutedParameter (Equiv.swap i j) d = d := by
  funext (l : Fin B.length)
  change d ((Equiv.swap i j)⁻¹ l) = d l
  rw [swap_inv_eq]
  by_cases hli : l = i
  · rw [hli, Equiv.swap_apply_left, hd]
  by_cases hlj : l = j
  · rw [hlj, Equiv.swap_apply_right, hd]
  exact congrArg d (Equiv.swap_apply_of_ne_of_ne hli hlj)

/-- For `u_i = u_j`, the exponent weights of `u` for `B` and of `τu = u` for `τB` coincide. -/
theorem exponentWeight_permutedShape_swap {i j : Fin B.length} (hij : j.val = i.val + 1)
    {d : Fin B.length → ℂ} (hd : d i = d j) (g : GeneralLinear N F) :
    exponentWeight (permutedShape B (Equiv.swap i j)) (permutedParameter (Equiv.swap i j) d) g =
      exponentWeight B d g := by
  rw [permutedParameter_swap_eq hd, exponentWeight_eq_tailGram, exponentWeight_eq_tailGram]
  congr 1
  exact sum_differences_congr hij _
    (L := fun r => Real.log (RCLike.re (tailGram (permutedShape B (Equiv.swap i j)) r g)))
    (L' := fun r => Real.log (RCLike.re (tailGram B r g)))
    (fun r hr => by simp only [tailGram_permutedShape_swap hij hr]) hd

/-! ### The Weyl representative and the inversion radical -/

theorem weylRepresentative_inv_apply (σ : Equiv.Perm (Fin B.length)) (a b : Fin N) :
    ((weylRepresentative F B σ)⁻¹ : GeneralLinear N F).val a b =
      (-1 : F) ^ titsExponent (B.blockPermutation σ⁻¹) a *
        (if (B.blockPermutation σ⁻¹)⁻¹ b = a then 1 else 0) := by
  have h1 : ((titsSign F (B.blockPermutation σ⁻¹))⁻¹ : GeneralLinear N F).val =
      Matrix.diagonal fun j => (-1 : F) ^ titsExponent (B.blockPermutation σ⁻¹) j := rfl
  rw [show (weylRepresentative F B σ)⁻¹ = (titsSign F (B.blockPermutation σ⁻¹))⁻¹ *
      (permutation N F (B.blockPermutation σ⁻¹))⁻¹ from mul_inv_rev _ _, Units.val_mul, h1,
    Matrix.diagonal_mul, permutation_inv, permutation_entry]

theorem weylRepresentative_inv_unitary (σ : Equiv.Perm (Fin B.length)) :
    ((weylRepresentative F B σ)⁻¹ : GeneralLinear N F).val *
      ((weylRepresentative F B σ)⁻¹ : GeneralLinear N F).valᴴ = 1 := by
  have hstar : ((weylRepresentative F B σ)⁻¹ : GeneralLinear N F).valᴴ =
      (weylRepresentative F B σ).val := by
    ext a b
    rw [Matrix.conjTranspose_apply, weylRepresentative_inv_apply]
    change _ = ((permutation N F (B.blockPermutation σ⁻¹) : Matrix (Fin N) (Fin N) F) *
      Matrix.diagonal fun j => (-1 : F) ^ titsExponent (B.blockPermutation σ⁻¹) j) a b
    rw [Matrix.mul_diagonal, permutation_entry]
    by_cases h : (B.blockPermutation σ⁻¹) b = a
    · have h' : (B.blockPermutation σ⁻¹)⁻¹ a = b := by
        rw [Equiv.Perm.inv_eq_iff_eq, h]
      simp [h, h', star_pow, star_neg, star_one]
    · have h' : ¬ (B.blockPermutation σ⁻¹)⁻¹ a = b := by
        rw [Equiv.Perm.inv_eq_iff_eq]
        exact fun e => h e.symm
      simp only [h, h', ↓reduceIte, mul_zero, zero_mul, star_zero]
  rw [hstar, ← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem isTailTriangular_weylRepresentative_inv {i j : Fin B.length}
    (hij : j.val = i.val + 1) {r : ℕ} (hr : r ≠ j.val) :
    IsTailTriangular B r
      ((weylRepresentative F B (Equiv.swap i j))⁻¹ : GeneralLinear N F).val := by
  intro a b ha hb
  rw [weylRepresentative_inv_apply]
  have hne : ¬ (B.blockPermutation (Equiv.swap i j)⁻¹)⁻¹ b = a := by
    intro e
    apply hb
    have hc := coordinateBlock_blockPermutation_inv B (Equiv.swap i j) b
    rw [e] at hc
    rw [hc, swap_inv_eq, le_swap_iff hij hr] at ha
    exact (le_coordinateBlock_permutedShape_swap_iff hij hr b).mp ha
  simp only [hne, ↓reduceIte, mul_zero]

theorem inversionRadical_apply_of_lt (σ : Equiv.Perm (Fin B.length))
    (x : InversionCoordinates B σ → F) {a b : Fin N} (hab : b < a) :
    (inversionRadical F B σ x : Matrix (Fin N) (Fin N) F) a b = 0 :=
  radicalMatrix_apply_of_lt (permutedShape B σ) _ hab

theorem inversionRadical_apply_self (σ : Equiv.Perm (Fin B.length))
    (x : InversionCoordinates B σ → F) (a : Fin N) :
    (inversionRadical F B σ x : Matrix (Fin N) (Fin N) F) a a = 1 :=
  radicalMatrix_apply_self (permutedShape B σ) _ a

theorem tailGram_weyl_radical_mul {i j : Fin B.length} (hij : j.val = i.val + 1) {r : ℕ}
    (hr : r ≠ j.val) (x : InversionCoordinates B (Equiv.swap i j) → F)
    (g : GeneralLinear N F) :
    tailGram B r ((weylRepresentative F B (Equiv.swap i j))⁻¹ *
      inversionRadical F B (Equiv.swap i j) x * g) = tailGram B r g := by
  have hlow := fun a b (h : b < a) => inversionRadical_apply_of_lt (Equiv.swap i j) x h
  rw [mul_assoc, tailGram_mul_of_isTailTriangular B (isTailTriangular_weylRepresentative_inv hij hr),
    normSq_det_tailPadding_of_unitary B (isTailTriangular_weylRepresentative_inv hij hr)
      (weylRepresentative_inv_unitary _),
    tailGram_mul_of_isTailTriangular B (isTailTriangular_of_upper B hlow r),
    det_tailPadding_of_upper B hlow (inversionRadical_apply_self _ x) r]
  simp

/-- The weight of `u`, `u_i = u_j`, along the integrand of the adjacent intertwining integral:
`w_u(w_τ⁻¹ n(x) g) = w_{τu}(g)`, the second weight for the permuted shape. -/
theorem exponentWeight_weyl_radical_mul {i j : Fin B.length} (hij : j.val = i.val + 1)
    {u : Fin B.length → ℂ} (hu : u i = u j) (x : InversionCoordinates B (Equiv.swap i j) → F)
    (g : GeneralLinear N F) :
    exponentWeight B u ((weylRepresentative F B (Equiv.swap i j))⁻¹ *
      inversionRadical F B (Equiv.swap i j) x * g) =
      exponentWeight (permutedShape B (Equiv.swap i j)) (permutedParameter (Equiv.swap i j) u)
        g := by
  rw [exponentWeight_permutedShape_swap hij hu]
  exact exponentWeight_congr_of_tailGram hij hu fun r hr => tailGram_weyl_radical_mul hij hr x g

/-! ### The adjacent intertwining integral at shifted exponents -/

theorem permutedParameter_add_sub (σ : Equiv.Perm (Fin B.length)) (t u : Fin B.length → ℂ) :
    permutedParameter σ (t + u) - permutedParameter σ t = permutedParameter σ u := by
  funext l
  simp [permutedParameter]

theorem mem_swap_inversions {i j : Fin B.length} (hij : j.val = i.val + 1)
    {ij : Fin B.length × Fin B.length}
    (h : ij ∈ permutationInversions B.length (Equiv.swap i j)) : ij = (i, j) := by
  rw [permutationInversions_adjacentSwap hij.symm] at h
  exact Finset.mem_singleton.mp h

theorem swap_chamber_open_nonempty {i j : Fin B.length} (hij : j.val = i.val + 1) (c : ℝ) :
    IsOpen {t : Fin B.length → ℂ | c < (t i - t j).re} ∧
      {t : Fin B.length → ℂ | c < (t i - t j).re}.Nonempty := by
  constructor
  · exact isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply i).sub (continuous_apply j)))
  · have hne : j ≠ i := fun e => by
      rw [e] at hij
      omega
    refine ⟨fun l => if l = i then ((c + 1 : ℝ) : ℂ) else 0, ?_⟩
    simp [hne]

variable [MeasurableSpace F]

/-- For `u_i = u_j`, the intertwining integral at `t + u` of `w_u f` is `w_{τu}` times the
intertwining integral at `t` of `f`. -/
theorem intertwiningIntegral_changeExponents {μ : AdditiveHaarMeasure F} {i j : Fin B.length}
    (hij : j.val = i.val + 1) {π : Blocks F B} {t u : Fin B.length → ℂ} (hu : u i = u j)
    {A : InducedMap π t (permutedBlocks (Equiv.swap i j) π)
      (permutedParameter (Equiv.swap i j) t)}
    {A' : InducedMap π (t + u) (permutedBlocks (Equiv.swap i j) π)
      (permutedParameter (Equiv.swap i j) (t + u))}
    (hA : IsIntertwiningIntegral μ (Equiv.swap i j) π t A)
    (hA' : IsIntertwiningIntegral μ (Equiv.swap i j) π (t + u) A')
    (f : inducedKFinite π t) :
    A'.1 (changeExponents B π t (t + u) f) =
      changeExponents (permutedShape B (Equiv.swap i j)) (permutedBlocks (Equiv.swap i j) π)
        (permutedParameter (Equiv.swap i j) t) (permutedParameter (Equiv.swap i j) (t + u))
        (A.1 f) := by
  apply Subtype.ext
  funext y
  rw [← (hA' _ y).2]
  change _ = exponentWeight (permutedShape B (Equiv.swap i j))
    (permutedParameter (Equiv.swap i j) (t + u) - permutedParameter (Equiv.swap i j) t) y *
      (A.1 f : GeneralLinear N F → ℂ) y
  rw [permutedParameter_add_sub, ← (hA f y).2, ← integral_const_mul]
  congr 1
  funext x
  change exponentWeight B (t + u - t) _ * (f : GeneralLinear N F → ℂ) _ = _
  rw [add_sub_cancel_left, exponentWeight_weyl_radical_mul hij hu]

/-- Shift invariance of a presentation of the unnormalized adjacent operator: for
`u_i = u_j`, the compact pictures of `M(τ, π, t + u)` and `M(τ, π, t)` agree, with
denominators cleared, at every `t`. -/
theorem unnormalized_shift_cleared {μ : AdditiveHaarMeasure F} {i j : Fin B.length}
    (hij : j.val = i.val + 1) {π : Blocks F B}
    {P₀ : MeromorphicFamily π (permutedBlocks (Equiv.swap i j) π) id
      (permutedParameter (Equiv.swap i j))}
    (hP₀ : IsUnnormalizedPresentation μ (Equiv.swap i j) π P₀) {u : Fin B.length → ℂ}
    (hu : u i = u j) (t : Fin B.length → ℂ) (f : inducedKFinite π 0) :
    P₀.den t • compactRestriction ((P₀.num (t + u)).1 (changeExponents B π 0 (t + u) f)) =
      P₀.den (t + u) • compactRestriction ((P₀.num t).1 (changeExponents B π 0 t f)) := by
  obtain ⟨c, hc⟩ := hP₀
  obtain ⟨hopen, hne⟩ := swap_chamber_open_nonempty hij c
  have hreg : ∀ s : Fin B.length → ℂ, c < (s i - s j).re →
      P₀.IsRegularAt s ∧ IsIntertwiningIntegral μ (Equiv.swap i j) π s (P₀.value s) := by
    intro s hs
    refine hc s fun ij hij' => ?_
    rw [mem_swap_inversions hij hij']
    exact hs
  have hshift : ∀ s : Fin B.length → ℂ, (s + u) i - (s + u) j = s i - s j := by
    intro s
    simp only [Pi.add_apply, hu]
    ring
  have hchart : ∀ s, compactRestriction ((P₀.num s).1 (changeExponents B π 0 s f)) =
      P₀.chartNumerator s (compactRestriction f) := by
    intro s
    rw [P₀.chart]
    exact congrArg _ (compactRestriction_changeExponents (π := π) (s := 0) (t := s) (f := f))
  rw [hchart, hchart]
  funext k m
  have hd1 : Differentiable ℂ fun s =>
      (P₀.den s • P₀.chartNumerator (s + u) (compactRestriction f)) k m := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact P₀.den_differentiable.mul
      ((P₀.chartNumerator_differentiable _ k m).comp (differentiable_id.add_const u))
  have hd2 : Differentiable ℂ fun s =>
      (P₀.den (s + u) • P₀.chartNumerator s (compactRestriction f)) k m := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (P₀.den_differentiable.comp (differentiable_id.add_const u)).mul
      (P₀.chartNumerator_differentiable _ k m)
  refine congrFun (Langlands.Analysis.eq_of_differentiable_eqOn_open hd1 hd2 hopen hne ?_) t
  intro s hs
  have hs' : c < ((s + u) i - (s + u) j).re := by
    rw [hshift]
    exact hs
  obtain ⟨hr, hA⟩ := hreg s hs
  obtain ⟨hr', hA'⟩ := hreg (s + u) hs'
  have key := congrArg compactRestriction
    (intertwiningIntegral_changeExponents hij hu hA hA' (changeExponents B π 0 s f))
  rw [compactRestriction_changeExponents, changeExponents_changeExponents] at key
  simp only [MeromorphicFamily.value, Submodule.coe_smul, LinearMap.smul_apply, map_smul] at key
  have key' : (P₀.den (s + u))⁻¹ • P₀.chartNumerator (s + u) (compactRestriction f) =
      (P₀.den s)⁻¹ • P₀.chartNumerator s (compactRestriction f) := by
    rw [← hchart, ← hchart]
    exact key
  have e := congrArg (fun φ => (P₀.den s * P₀.den (s + u)) • φ) key'
  simp only [smul_smul] at e
  have hr0 : P₀.den s ≠ 0 := hr
  have hr0' : P₀.den (s + u) ≠ 0 := hr'
  rw [show P₀.den s * P₀.den (s + u) * (P₀.den (s + u))⁻¹ = P₀.den s by field_simp,
    show P₀.den s * P₀.den (s + u) * (P₀.den s)⁻¹ = P₀.den (s + u) by field_simp] at e
  exact congrFun (congrFun e k) m

/-- The normalizing factor of an adjacent transposition depends only on `s_i - s_j`. -/
theorem normalizingNumerator_swap_add {S : ParameterSystem F} {i j : Fin B.length}
    (hij : j.val = i.val + 1) (ds : Fin B.length → List S.Param) {u : Fin B.length → ℂ}
    (hu : u i = u j) (t : Fin B.length → ℂ) :
    normalizingNumerator S (Equiv.swap i j) ds (t + u) =
      normalizingNumerator S (Equiv.swap i j) ds t := by
  unfold normalizingNumerator
  refine Finset.prod_congr rfl fun ij hij' => ?_
  rw [mem_swap_inversions hij hij']
  dsimp only
  rw [add_sub_assoc, add_sub_assoc, Pi.add_apply, Pi.add_apply, hu, add_sub_add_right_eq_sub]

theorem normalizingDenominator_swap_add {S : ParameterSystem F} {i j : Fin B.length}
    (hij : j.val = i.val + 1) (ds : Fin B.length → List S.Param) (a : Fˣ)
    {u : Fin B.length → ℂ} (hu : u i = u j) (t : Fin B.length → ℂ) :
    normalizingDenominator S (Equiv.swap i j) ds a (t + u) =
      normalizingDenominator S (Equiv.swap i j) ds a t := by
  unfold normalizingDenominator
  refine Finset.prod_congr rfl fun ij hij' => ?_
  rw [mem_swap_inversions hij hij']
  dsimp only
  rw [Pi.add_apply, Pi.add_apply, hu, add_sub_add_right_eq_sub]

/-- Shift invariance of a normalized presentation of the adjacent operator: for `u_i = u_j`,
the compact pictures of `N(τ, π, t + u)` and `N(τ, π, t)` agree, with denominators cleared,
at every `t`. The hypothesis `hN` asks that, for every family `ds` of lists of parameters of
`S`, the numerator of the normalizing factor not vanish identically. -/
theorem normalized_shift_cleared {S : ParameterSystem F} {a : Fˣ} {i j : Fin B.length}
    (hij : j.val = i.val + 1) {π : Blocks F B}
    {P : MeromorphicFamily π (permutedBlocks (Equiv.swap i j) π) id
      (permutedParameter (Equiv.swap i j))}
    (hP : IsNormalizedPresentation S a (Equiv.swap i j) π P)
    (hN : ∀ ds : Fin B.length → List S.Param,
      ∃ t, normalizingNumerator S (Equiv.swap i j) ds t ≠ 0)
    {u : Fin B.length → ℂ} (hu : u i = u j) (t : Fin B.length → ℂ) (f : inducedKFinite π 0) :
    P.den t • compactRestriction ((P.num (t + u)).1 (changeExponents B π 0 (t + u) f)) =
      P.den (t + u) • compactRestriction ((P.num t).1 (changeExponents B π 0 t f)) := by
  obtain ⟨ds, P₀, -, hP₀, hrel⟩ := hP
  obtain ⟨X, hX⟩ : ∃ X : (Fin B.length → ℂ) → CompactChart F (permutedShape B (Equiv.swap i j)),
      ∀ s, compactRestriction ((P.num s).1 (changeExponents B π 0 s f)) = X s :=
    ⟨_, fun s => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin B.length → ℂ) → CompactChart F (permutedShape B (Equiv.swap i j)),
      ∀ s, compactRestriction ((P₀.num s).1 (changeExponents B π 0 s f)) = Y s :=
    ⟨_, fun s => rfl⟩
  have hXY : ∀ s, (normalizingNumerator S (Equiv.swap i j) ds s * P₀.den s) • X s =
      (P.den s * normalizingDenominator S (Equiv.swap i j) ds a s) • Y s := by
    intro s
    have h := congrArg (fun A : InducedMap π (id s) (permutedBlocks (Equiv.swap i j) π)
      (permutedParameter (Equiv.swap i j) s) =>
        compactRestriction (A.1 (changeExponents B π 0 s f))) (hrel s)
    simp only [Submodule.coe_smul, LinearMap.smul_apply, map_smul] at h
    rw [← hX, ← hY]
    exact h
  have hSI : ∀ s, P₀.den s • Y (s + u) = P₀.den (s + u) • Y s := by
    intro s
    rw [← hY, ← hY]
    exact unnormalized_shift_cleared hij hP₀ hu s f
  set n := normalizingNumerator S (Equiv.swap i j) ds with hn
  have hmul : ∀ s, (n s * P₀.den s * P₀.den (s + u)) • (P.den s • X (s + u)) =
      (n s * P₀.den s * P₀.den (s + u)) • (P.den (s + u) • X s) := by
    intro s
    have e1 := hXY s
    have e2 := hXY (s + u)
    rw [hn, normalizingNumerator_swap_add hij ds hu, ← hn,
      normalizingDenominator_swap_add hij ds a hu] at e2
    calc (n s * P₀.den s * P₀.den (s + u)) • (P.den s • X (s + u))
        = (P.den s * P₀.den s) • ((n s * P₀.den (s + u)) • X (s + u)) := by
          rw [smul_smul, smul_smul]
          congr 1
          ring
      _ = (P.den s * P₀.den s) • ((P.den (s + u) *
            normalizingDenominator S (Equiv.swap i j) ds a s) • Y (s + u)) := by rw [e2]
      _ = (P.den s * P.den (s + u) * normalizingDenominator S (Equiv.swap i j) ds a s) •
            (P₀.den s • Y (s + u)) := by
          rw [smul_smul, smul_smul]
          congr 1
          ring
      _ = (P.den s * P.den (s + u) * normalizingDenominator S (Equiv.swap i j) ds a s) •
            (P₀.den (s + u) • Y s) := by rw [hSI]
      _ = (P.den (s + u) * P₀.den (s + u)) •
            ((P.den s * normalizingDenominator S (Equiv.swap i j) ds a s) • Y s) := by
          rw [smul_smul, smul_smul]
          congr 1
          ring
      _ = (P.den (s + u) * P₀.den (s + u)) • ((n s * P₀.den s) • X s) := by rw [e1]
      _ = (n s * P₀.den s * P₀.den (s + u)) • (P.den (s + u) • X s) := by
          rw [smul_smul, smul_smul]
          congr 1
          ring
  -- Cancel on the open set where the factor does not vanish, then continue.
  have hgd : Differentiable ℂ fun s => n s * P₀.den s * P₀.den (s + u) :=
    ((normalizingNumerator_differentiable _ ds).mul P₀.den_differentiable).mul
      (P₀.den_differentiable.comp (differentiable_id.add_const u))
  have hgne : ∃ s, n s * P₀.den s * P₀.den (s + u) ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := P₀.den_ne_zero
    have d1 := dense_ne_zero_of_differentiable (normalizingNumerator_differentiable _ ds) (hN ds)
    have d2 := dense_ne_zero_of_differentiable P₀.den_differentiable ⟨t₀, ht₀⟩
    have d3 := dense_ne_zero_of_differentiable
      (P₀.den_differentiable.comp (differentiable_id.add_const u)) ⟨t₀ - u, by simpa using ht₀⟩
    have o1 : IsOpen {s | n s ≠ 0} :=
      isOpen_ne_fun (normalizingNumerator_differentiable _ ds).continuous continuous_const
    have o2 : IsOpen {s | P₀.den s ≠ 0} :=
      isOpen_ne_fun P₀.den_differentiable.continuous continuous_const
    obtain ⟨s, ⟨⟨h1, h2⟩, h3⟩⟩ := ((d1.inter_of_isOpen_left d2 o1).inter_of_isOpen_left d3
      (o1.inter o2)).nonempty
    exact ⟨s, mul_ne_zero (mul_ne_zero h1 h2) h3⟩
  have hXchart : ∀ s, X s = P.chartNumerator s (compactRestriction f) := by
    intro s
    rw [← hX, P.chart]
    exact congrArg _ (compactRestriction_changeExponents (π := π) (s := 0) (t := s) (f := f))
  rw [hX, hX]
  funext k m
  have hd1 : Differentiable ℂ fun s => (P.den s • X (s + u)) k m := by
    simp only [hXchart, Pi.smul_apply, smul_eq_mul]
    exact P.den_differentiable.mul
      ((P.chartNumerator_differentiable _ k m).comp (differentiable_id.add_const u))
  have hd2 : Differentiable ℂ fun s => (P.den (s + u) • X s) k m := by
    simp only [hXchart, Pi.smul_apply, smul_eq_mul]
    exact (P.den_differentiable.comp (differentiable_id.add_const u)).mul
      (P.chartNumerator_differentiable _ k m)
  obtain ⟨s₀, hs₀⟩ := hgne
  refine congrFun (Langlands.Analysis.eq_of_differentiable_eqOn_open hd1 hd2
    (isOpen_ne_fun hgd.continuous continuous_const) ⟨s₀, hs₀⟩ ?_) t
  intro s hs
  have e := smul_right_injective _ (hs : n s * P₀.den s * P₀.den (s + u) ≠ 0) (hmul s)
  exact congrFun (congrFun e k) m
