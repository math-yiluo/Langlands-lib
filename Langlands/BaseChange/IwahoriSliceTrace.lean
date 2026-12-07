import Langlands.BaseChange.SteinbergIwahoriRotationTrace
import Langlands.Representation.Character.CornerTrace
import Langlands.Representation.Geometric.BlockWeylCutProof
import Langlands.Representation.Geometric.WeylUniquenessProof
import Langlands.HarmonicAnalysis.Distribution.RenardEssentialProductsKernels
import Langlands.Representation.Jacquet.FixedVectorsGenerationProof
import Langlands.BaseChange.CyclicInductionLieParahoricShift

/-! # Traces on determinant slices of the Iwahori order

Let `I` be the standard Iwahori subgroup of `GL_{m+1}(F)` and `Lie I` its order (integral
matrices whose entries below the diagonal lie in the maximal ideal). For an integer `a`, the
determinant slice `S_a` is the set of invertible `x ∈ Lie I` with `|det x| = |ϖ|^a`. Let `ρ` be
an admissible representation whose `I`-fixed space is a line, whose fixed spaces under the other
standard parahoric subgroups are zero, and on which `ζ` acts on the fixed line by `(-1)^m`.
Then the character of `ρ` takes the value `mes(I)` on the characteristic function of `S_a` for
`a ≥ 0`, and `0` for `a < 0`. This is the case `α = (1, …, 1)` of Waldspurger's lemma V 10.
See the paired Markdown.
-/

noncomputable section

open Matrix MeasureTheory ValuativeRel Langlands.GeneralLinear Langlands.Hecke
open Langlands.HarmonicAnalysis Langlands.BushnellKutzko.SplitTypeJacquet Langlands.Geometric

namespace Langlands.BaseChange

universe u v

namespace IwahoriSliceTrace

section Matrices

variable {F : Type u} [Field F] [ValuativeRel F] {m : ℕ}

/-- All entries are integral. -/
def Integral (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) : Prop :=
  ∀ p q, valuation F (x p q) ≤ 1

/-- The entries strictly below the diagonal lie in the maximal ideal. -/
def Low (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) : Prop :=
  ∀ p q : Fin (m + 1), q < p → valuation F (x p q) < 1

/-- The entries strictly below the diagonal lie in the maximal ideal, except possibly the
entry in position `(i + 1, i)`. -/
def LowExcept (i : ℕ) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) : Prop :=
  ∀ p q : Fin (m + 1), q < p → ¬ ((p : ℕ) = i + 1 ∧ (q : ℕ) = i) → valuation F (x p q) < 1

/-- The diagonal entries indexed by `T` lie in the maximal ideal. -/
def Dg (T : Finset (Fin (m + 1))) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) : Prop :=
  ∀ j ∈ T, valuation F (x j j) < 1

theorem val_mul_lt_one_left {a b : F} (ha : valuation F a < 1) (hb : valuation F b ≤ 1) :
    valuation F (a * b) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem val_mul_lt_one_right {a b : F} (ha : valuation F a ≤ 1) (hb : valuation F b < 1) :
    valuation F (a * b) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

theorem integral_mul {x y : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hx : Integral x)
    (hy : Integral y) : Integral (x * y) := by
  intro p q
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun r _ => ?_
  rw [map_mul]
  exact mul_le_one' (hx p r) (hy r q)

theorem low_mul {x y : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hx : Integral x) (hxl : Low x)
    (hy : Integral y) (hyl : Low y) : Low (x * y) := by
  intro p q hqp
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun r _ => ?_
  by_cases hrp : r < p
  · exact val_mul_lt_one_left (hxl p r hrp) (hy r q)
  · exact val_mul_lt_one_right (hx p r) (hyl r q (lt_of_lt_of_le hqp (not_lt.mp hrp)))

/-- Left multiplication by a matrix of `Lie I_{s_i}` preserves `Low` and `Dg T` when `i ∈ T`
and `i + 1 ∉ T`. -/
theorem low_dg_mul_left {i : ℕ} {T : Finset (Fin (m + 1))}
    {k x : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hk : Integral k) (hk' : LowExcept i k)
    (hx : Integral x) (hxl : Low x) (hxd : Dg T x)
    (hiT : ∀ j : Fin (m + 1), (j : ℕ) = i → j ∈ T)
    (hiT' : ∀ j : Fin (m + 1), (j : ℕ) = i + 1 → j ∉ T) :
    Low (k * x) ∧ Dg T (k * x) := by
  refine ⟨fun p q hqp => ?_, fun j hj => ?_⟩
  · rw [Matrix.mul_apply]
    refine Valuation.map_sum_lt _ one_ne_zero fun r _ => ?_
    by_cases hrp : r < p
    · by_cases hex : (p : ℕ) = i + 1 ∧ (r : ℕ) = i
      · refine val_mul_lt_one_right (hk p r) ?_
        have hqr : q ≤ r := by
          rw [Fin.le_iff_val_le_val]
          have := Fin.lt_def.mp hqp
          omega
        rcases lt_or_eq_of_le hqr with h | h
        · exact hxl r q h
        · subst h
          exact hxd q (hiT q hex.2)
      · exact val_mul_lt_one_left (hk' p r hrp hex) (hx r q)
    · exact val_mul_lt_one_right (hk p r) (hxl r q (lt_of_lt_of_le hqp (not_lt.mp hrp)))
  · rw [Matrix.mul_apply]
    refine Valuation.map_sum_lt _ one_ne_zero fun r _ => ?_
    rcases lt_trichotomy r j with h | h | h
    · have hex : ¬ ((j : ℕ) = i + 1 ∧ (r : ℕ) = i) := fun he => hiT' j he.1 hj
      exact val_mul_lt_one_left (hk' j r h hex) (hx r j)
    · subst h
      exact val_mul_lt_one_right (hk r r) (hxd r hj)
    · exact val_mul_lt_one_right (hk j r) (hxl r j h)

/-- Right multiplication by a matrix of `Lie I_{s_i}` preserves `Low` and `Dg T` when `i ∉ T`
and `i + 1 ∈ T`. -/
theorem low_dg_mul_right {i : ℕ} {T : Finset (Fin (m + 1))}
    {x k : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hx : Integral x) (hxl : Low x)
    (hxd : Dg T x) (hk : Integral k) (hk' : LowExcept i k)
    (hiT : ∀ j : Fin (m + 1), (j : ℕ) = i → j ∉ T)
    (hiT' : ∀ j : Fin (m + 1), (j : ℕ) = i + 1 → j ∈ T) :
    Low (x * k) ∧ Dg T (x * k) := by
  refine ⟨fun p q hqp => ?_, fun j hj => ?_⟩
  · rw [Matrix.mul_apply]
    refine Valuation.map_sum_lt _ one_ne_zero fun r _ => ?_
    by_cases hrp : r < p
    · exact val_mul_lt_one_left (hxl p r hrp) (hk r q)
    · have hqr : q < r := lt_of_lt_of_le hqp (not_lt.mp hrp)
      by_cases hex : (r : ℕ) = i + 1 ∧ (q : ℕ) = i
      · have hpr : p = r := by
          apply Fin.ext
          have h1 := Fin.lt_def.mp hqp
          have h2 := Fin.le_iff_val_le_val.mp (not_lt.mp hrp)
          omega
        subst hpr
        exact val_mul_lt_one_left (hxd p (hiT' p hex.1)) (hk p q)
      · exact val_mul_lt_one_right (hx p r) (hk' r q hqr hex)
  · rw [Matrix.mul_apply]
    refine Valuation.map_sum_lt _ one_ne_zero fun r _ => ?_
    rcases lt_trichotomy r j with h | h | h
    · exact val_mul_lt_one_left (hxl j r h) (hk r j)
    · subst h
      exact val_mul_lt_one_left (hxd r hj) (hk r r)
    · have hex : ¬ ((r : ℕ) = i + 1 ∧ (j : ℕ) = i) := fun he => hiT j he.2 hj
      exact val_mul_lt_one_right (hx j r) (hk' r j h hex)

/-- Right multiplication by a matrix of `Lie I` preserves `Low` and `Dg T`. -/
theorem dg_mul_right_low {T : Finset (Fin (m + 1))}
    {x k : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hx : Integral x) (hxl : Low x)
    (hxd : Dg T x) (hk : Integral k) (hkl : Low k) : Dg T (x * k) := by
  intro j hj
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun r _ => ?_
  rcases lt_trichotomy r j with h | h | h
  · exact val_mul_lt_one_left (hxl j r h) (hk r j)
  · subst h
    exact val_mul_lt_one_left (hxd r hj) (hk r r)
  · exact val_mul_lt_one_right (hx j r) (hkl r j h)

/-- The determinant of an integral matrix is integral. -/
theorem val_det_le_one {x : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hx : Integral x) :
    valuation F x.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul, map_prod]
  refine mul_le_one' ?_ (Finset.prod_le_one fun i _ => hx _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- A permutation that moves no index upward is the identity. -/
theorem perm_eq_one_of_forall_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : ∀ i, σ i ≤ i) :
    σ = 1 := by
  have hsum : ∑ i, ((σ i : Fin n) : ℕ) = ∑ i, ((i : Fin n) : ℕ) :=
    Equiv.sum_comp σ (fun i : Fin n => (i : ℕ))
  have hall := (Finset.sum_eq_sum_iff_of_le (fun i _ => Fin.le_iff_val_le_val.mp (h i))).mp hsum
  ext i
  exact congrArg Fin.val (Fin.ext (hall i (Finset.mem_univ i)))

/-- A matrix of `Lie I` whose diagonal entries are all units has a unit determinant. -/
theorem val_det_eq_one {x : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hx : Integral x)
    (hxl : Low x) (hd : ∀ j, ¬ valuation F (x j j) < 1) : valuation F x.det = 1 := by
  classical
  have hd1 : ∀ j, valuation F (x j j) = 1 := fun j => le_antisymm (hx j j) (not_lt.mp (hd j))
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  have hmain : valuation F (Equiv.Perm.sign (1 : Equiv.Perm (Fin (m + 1))) •
      ∏ i, x ((1 : Equiv.Perm (Fin (m + 1))) i) i) = 1 := by
    simp [map_prod, hd1]
  have hrest : valuation F (∑ σ ∈ Finset.univ.erase 1,
      Equiv.Perm.sign σ • ∏ i, x (σ i) i) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun σ hσ => ?_
    have hne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    obtain ⟨i, hi⟩ : ∃ i, i < σ i := by
      by_contra hcon
      push Not at hcon
      exact hne (perm_eq_one_of_forall_le σ hcon)
    rw [Units.smul_def, zsmul_eq_mul, map_mul, map_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hsign : valuation F ((Equiv.Perm.sign σ : ℤ) : F) ≤ 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' hsign) ?_
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (Finset.prod_le_one fun j _ => hx _ _))
      (hxl _ _ hi)
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [hmain]; exact hrest), hmain]

end Matrices

section Shapes

variable {F : Type u} [Field F] [ValuativeRel F] {m : ℕ}

theorem blockIndex_singletons (k : Fin (m + 1)) :
    blockIndex (BlockShape.singletons (m + 1)) k = k := by
  have h := blockIndex_index (BlockShape.singletons (m + 1)) k (0 : Fin 1)
  simpa only [BlockShape.singletons_index (n := m + 1) k (0 : Fin 1)] using h

theorem blkOf_singletons (k : Fin (m + 1)) :
    blkOf (BlockShape.singletons (m + 1)) k = k :=
  congrArg Fin.val (blockIndex_singletons k)

/-- The order of the Iwahori subgroup consists of the integral matrices whose entries below the
diagonal lie in the maximal ideal. -/
theorem inOrd_singletons_iff (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    InOrd (blkOf (BlockShape.singletons (m + 1))) x ↔ Integral x ∧ Low x := by
  simp only [InOrd, Integral, Low, blkOf_singletons]
  constructor
  · intro h
    exact ⟨fun p q => (h p q).1, fun p q hqp => (h p q).2 (Fin.lt_def.mp hqp)⟩
  · rintro ⟨h1, h2⟩ p q
    exact ⟨h1 p q, fun hqp => h2 p q (Fin.lt_def.mpr hqp)⟩

/-- The block shape of `m + 1` whose only block of size two is `{i, i + 1}`: every interior
boundary is a cut except the one after `i`. -/
def adjShape (i : Fin m) : BlockShape (m + 1) :=
  (BlockShape.cutEquiv (m + 1)).symm (Finset.univ.erase i)

theorem cuts_adjShape (i : Fin m) : (adjShape i).cuts = Finset.univ.erase i :=
  BlockShape.cuts_cutEquiv_symm _

/-- A matrix of the order of `adjShape i` is integral, and its entries below the diagonal lie in
the maximal ideal except possibly the entry in position `(i + 1, i)`. -/
theorem lowExcept_of_inOrd_adjShape (i : Fin m) {x : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hx : InOrd (blkOf (adjShape i)) x) : Integral x ∧ LowExcept (i : ℕ) x := by
  refine ⟨fun p q => (hx p q).1, fun p q hqp hex => (hx p q).2 ?_⟩
  have hle := blockIndex_monotone (adjShape i) hqp.le
  have hq := Fin.lt_def.mp hqp
  have hne : blockIndex (adjShape i) q ≠ blockIndex (adjShape i) p := by
    rw [Ne, blockIndex_eq_iff_cut_sides, cuts_adjShape]
    intro h
    have hjm : (if (q : ℕ) = i then (q : ℕ) + 1 else q) < m := by
      have := p.isLt
      split_ifs with hqi
      · have : (p : ℕ) ≠ i + 1 := fun hp => hex ⟨hp, hqi⟩
        omega
      · omega
    have hji : (⟨_, hjm⟩ : Fin m) ≠ i := by
      intro hj
      have := congrArg Fin.val hj
      simp only at this
      split_ifs at this <;> omega
    have h' := h ⟨_, hjm⟩ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
    simp only at h'
    split_ifs at h' with hqi
    · have : (p : ℕ) ≠ i + 1 := fun hp => hex ⟨hp, hqi⟩
      omega
    · omega
  exact Fin.lt_def.mp (lt_of_le_of_ne hle hne)

theorem adjShape_ne_singletons (i : Fin m) : adjShape i ≠ BlockShape.singletons (m + 1) := by
  have key : ∀ B : BlockShape (m + 1), B = BlockShape.singletons (m + 1) →
      blockIndex B ⟨i, by omega⟩ ≠ blockIndex B ⟨i + 1, by omega⟩ := by
    rintro B rfl h
    rw [blockIndex_singletons, blockIndex_singletons] at h
    have := congrArg Fin.val h
    simp at this
  intro h
  refine key _ h ?_
  rw [blockIndex_eq_iff_cut_sides, cuts_adjShape]
  intro j hj
  have hji : (j : ℕ) ≠ i := fun h' => (Finset.mem_erase.mp hj).1 (Fin.ext h')
  simp only
  omega

end Shapes

section Slices

variable {F : Type u} [Field F] [ValuativeRel F] {m : ℕ}

/-- The determinant slice `{x ∈ Lie I invertible : |det x| = |ϖ|^a}` with the diagonal entries
indexed by `T` in the maximal ideal. -/
def slice (π : 𝒪[F]) (a : ℤ) (T : Finset (Fin (m + 1))) : Set (GL (Fin (m + 1)) F) :=
  {x | Integral (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∧
    Low (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∧
    valuation F (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = valuation F (π : F) ^ a ∧
    Dg T (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F)}

/-- An element of a standard parahoric subgroup has a determinant of valuation one. -/
theorem valuation_det_of_mem_J0 {blk : Fin (m + 1) → ℕ} {g : GL (Fin (m + 1)) F}
    (hg : g ∈ J0 F blk) : valuation F (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = 1 := by
  obtain ⟨k, rfl⟩ := J0_le_Kint blk hg
  have hk : IsUnit ((k : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝒪[F]).det) :=
    (Matrix.GeneralLinearGroup.det k).isUnit
  have h := (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one.mp hk
  rw [← h]
  congr 1
  exact (RingHom.map_det (valuation F).integer.subtype _).symm

theorem mul_mem_iff_of_left {G : Type*} [Group G] {S : Set G} {H : Subgroup G}
    (h : ∀ k ∈ H, ∀ x ∈ S, k * x ∈ S) {k : G} (hk : k ∈ H) (x : G) : k * x ∈ S ↔ x ∈ S :=
  ⟨fun hx => by simpa using h _ (H.inv_mem hk) _ hx, h k hk x⟩

theorem mul_mem_iff_of_right {G : Type*} [Group G] {S : Set G} {H : Subgroup G}
    (h : ∀ k ∈ H, ∀ x ∈ S, x * k ∈ S) {k : G} (hk : k ∈ H) (x : G) : x * k ∈ S ↔ x ∈ S :=
  ⟨fun hx => by simpa using h _ (H.inv_mem hk) _ hx, h k hk x⟩

/-- If `i ∈ T` and `i + 1 ∉ T`, the slice is stable under left multiplication by the parahoric
subgroup of `adjShape i`. -/
theorem mul_mem_slice_left (π : 𝒪[F]) (a : ℤ) (i : Fin m) {T : Finset (Fin (m + 1))}
    (hiT : ∀ j : Fin (m + 1), (j : ℕ) = i → j ∈ T)
    (hiT' : ∀ j : Fin (m + 1), (j : ℕ) = i + 1 → j ∉ T) :
    ∀ k ∈ J0 F (blkOf (adjShape i)), ∀ x ∈ slice π a T, k * x ∈ slice π a T := by
  rintro k hk x ⟨hxi, hxl, hxd, hxT⟩
  obtain ⟨hki, hkl⟩ := lowExcept_of_inOrd_adjShape i hk.1
  obtain ⟨h1, h2⟩ := low_dg_mul_left hki hkl hxi hxl hxT hiT hiT'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Units.val_mul]; exact integral_mul hki hxi
  · rw [Units.val_mul]; exact h1
  · rw [Units.val_mul, Matrix.det_mul, map_mul, valuation_det_of_mem_J0 hk, one_mul]; exact hxd
  · rw [Units.val_mul]; exact h2

/-- If `i ∉ T` and `i + 1 ∈ T`, the slice is stable under right multiplication by the parahoric
subgroup of `adjShape i`. -/
theorem mul_mem_slice_right (π : 𝒪[F]) (a : ℤ) (i : Fin m) {T : Finset (Fin (m + 1))}
    (hiT : ∀ j : Fin (m + 1), (j : ℕ) = i → j ∉ T)
    (hiT' : ∀ j : Fin (m + 1), (j : ℕ) = i + 1 → j ∈ T) :
    ∀ k ∈ J0 F (blkOf (adjShape i)), ∀ x ∈ slice π a T, x * k ∈ slice π a T := by
  rintro k hk x ⟨hxi, hxl, hxd, hxT⟩
  obtain ⟨hki, hkl⟩ := lowExcept_of_inOrd_adjShape i hk.1
  obtain ⟨h1, h2⟩ := low_dg_mul_right hxi hxl hxT hki hkl hiT hiT'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Units.val_mul]; exact integral_mul hxi hki
  · rw [Units.val_mul]; exact h1
  · rw [Units.val_mul, Matrix.det_mul, map_mul, valuation_det_of_mem_J0 hk, mul_one]; exact hxd
  · rw [Units.val_mul]; exact h2

/-- Every slice is stable under right multiplication by the Iwahori subgroup. -/
theorem mul_mem_slice_iwahori_right (π : 𝒪[F]) (a : ℤ) (T : Finset (Fin (m + 1))) :
    ∀ k ∈ J0 F (blkOf (BlockShape.singletons (m + 1))), ∀ x ∈ slice π a T,
      x * k ∈ slice π a T := by
  rintro k hk x ⟨hxi, hxl, hxd, hxT⟩
  obtain ⟨hki, hkl⟩ := (inOrd_singletons_iff _).mp hk.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Units.val_mul]; exact integral_mul hxi hki
  · rw [Units.val_mul]; exact low_mul hxi hxl hki hkl
  · rw [Units.val_mul, Matrix.det_mul, map_mul, valuation_det_of_mem_J0 hk, mul_one]; exact hxd
  · rw [Units.val_mul]; exact dg_mul_right_low hxi hxl hxT hki hkl

/-- The slice with no diagonal condition is stable under left multiplication by the Iwahori
subgroup. -/
theorem mul_mem_slice_iwahori_left (π : 𝒪[F]) (a : ℤ) :
    ∀ k ∈ J0 F (blkOf (BlockShape.singletons (m + 1))), ∀ x ∈ slice π a (∅ : Finset (Fin (m + 1))),
      k * x ∈ slice π a ∅ := by
  rintro k hk x ⟨hxi, hxl, hxd, -⟩
  obtain ⟨hki, hkl⟩ := (inOrd_singletons_iff _).mp hk.1
  refine ⟨?_, ?_, ?_, fun j hj => by simp at hj⟩
  · rw [Units.val_mul]; exact integral_mul hki hxi
  · rw [Units.val_mul]; exact low_mul hki hkl hxi hxl
  · rw [Units.val_mul, Matrix.det_mul, map_mul, valuation_det_of_mem_J0 hk, one_mul]; exact hxd

end Slices

section Rotation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)

include hπ in
/-- An element of the maximal ideal has valuation at most that of the uniformizer. -/
theorem val_le_val_uniformizer {z : F} (hz : valuation F z < 1) :
    valuation F z ≤ valuation F (π : F) := by
  let z' : 𝒪[F] := ⟨z, hz.le⟩
  have hmem : z' ∈ IsLocalRing.maximalIdeal 𝒪[F] := (valuation F).mem_maximalIdeal_iff.mpr hz
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ, Ideal.mem_span_singleton]
    at hmem
  obtain ⟨w, hw⟩ := hmem
  have hz' : z = (π : F) * (w : F) := congrArg Subtype.val hw
  rw [hz', map_mul]
  exact mul_le_of_le_one_right' w.2

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hπ in
theorem val_ne_zero_uniformizer : valuation F (π : F) ≠ 0 := by
  rw [Ne, map_eq_zero]
  exact fun h => hπ.ne_zero (Subtype.ext h)

include hπ in
/-- If `ϖ z` lies in the maximal ideal then `z` is integral. -/
theorem val_le_one_of_uniformizer_mul {z : F} (hz : valuation F ((π : F) * z) < 1) :
    valuation F z ≤ 1 := by
  have h := val_le_val_uniformizer hπ hz
  rw [map_mul] at h
  have h' := mul_le_mul_right h (valuation F (π : F))⁻¹
  rwa [← mul_assoc, inv_mul_cancel₀ (val_ne_zero_uniformizer hπ), one_mul] at h'

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The matrix of `ζ` is `diag(1, …, 1, ϖ)` times the permutation matrix of the rotation. -/
theorem coe_iwahoriRotation_eq :
    (iwahoriRotation hπ m : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      diagonal (rotationWeight m π) * (finRotate (m + 1)).permMatrix F := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have hact : (iwahoriRotation hπ m).val *ᵥ v = rotationEquiv hπ m v := by
    change (Matrix.mulVecLin (iwahoriRotation hπ m).val) v = _
    rw [← Matrix.GeneralLinearGroup.coe_toLin (iwahoriRotation hπ m),
      toLin_iwahoriRotation, rotationUnit_apply]
  simp only [Matrix.toLin'_apply, hact, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  funext i
  rw [Matrix.mulVec_diagonal, rotationEquiv_apply]
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `det ζ = (-1)^m ϖ`. -/
theorem det_iwahoriRotation :
    (iwahoriRotation hπ m : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = (-1) ^ m * (π : F) := by
  rw [coe_iwahoriRotation_eq, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation,
    sign_finRotate]
  unfold rotationWeight
  rw [Fintype.prod_ite_eq']
  push_cast
  ring

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The rows of `ζ y`: `(ζ y)_{p q} = w_p y_{p+1, q}` with `w_p = ϖ` for `p = m` and `1`
otherwise, the row index taken cyclically. -/
theorem iwahoriRotation_mul_apply (y : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (p q : Fin (m + 1)) :
    ((iwahoriRotation hπ m : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * y) p q =
      rotationWeight m π p * y (finRotate (m + 1) p) q := by
  rw [coe_iwahoriRotation_eq, Matrix.mul_assoc, Matrix.diagonal_mul]
  congr 1
  change (((finRotate (m + 1)).toPEquiv.toMatrix : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * y) p q = _
  rw [PEquiv.toMatrix_toPEquiv_mul]
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem rotationWeight_last : rotationWeight m π (Fin.last m) = π := by
  simp [rotationWeight]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem rotationWeight_of_ne_last {p : Fin (m + 1)} (hp : p ≠ Fin.last m) :
    rotationWeight m π p = 1 := by
  simp [rotationWeight, hp]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem val_rotationWeight_le_one (p : Fin (m + 1)) : valuation F (rotationWeight m π p) ≤ 1 := by
  unfold rotationWeight
  split_ifs
  · exact π.2
  · rw [map_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `|det ζ| = |ϖ|`. -/
theorem val_det_iwahoriRotation :
    valuation F (iwahoriRotation hπ m : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det =
      valuation F (π : F) := by
  rw [det_iwahoriRotation, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]

include hπ in
/-- Left multiplication by `ζ` maps the slice of `|ϖ|^{a-1}` with no diagonal condition onto the
slice of `|ϖ|^a` whose diagonal lies entirely in the maximal ideal. -/
theorem iwahoriRotation_mul_mem_slice_iff (a : ℤ) (y : GL (Fin (m + 1)) F) :
    iwahoriRotation hπ m * y ∈ slice π a Finset.univ ↔ y ∈ slice π (a - 1) ∅ := by
  have hent := iwahoriRotation_mul_apply hπ (y : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
  have hπ0 := val_ne_zero_uniformizer hπ
  have hdet_iff : valuation F ((iwahoriRotation hπ m * y : GL (Fin (m + 1)) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = valuation F (π : F) ^ a ↔
      valuation F (y : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det =
        valuation F (π : F) ^ (a - 1) := by
    rw [Units.val_mul, Matrix.det_mul, map_mul, val_det_iwahoriRotation, zpow_sub_one₀ hπ0,
      eq_mul_inv_iff_mul_eq₀ hπ0, mul_comm]
  constructor
  · rintro ⟨hxi, hxl, hxd, hxT⟩
    rw [Units.val_mul] at hxi hxl hxT
    refine ⟨fun r q => ?_, fun r q hqr => ?_, hdet_iff.mp hxd, fun j hj => by simp at hj⟩
    · obtain ⟨p, rfl⟩ := (finRotate (m + 1)).surjective r
      have h := hent p q
      by_cases hp : p = Fin.last m
      · subst hp
        rw [rotationWeight_last] at h
        apply val_le_one_of_uniformizer_mul hπ
        rw [← h]
        rcases lt_or_eq_of_le (Fin.le_last q) with hq | hq
        · exact hxl _ _ hq
        · rw [hq]
          exact hxT _ (Finset.mem_univ _)
      · rw [rotationWeight_of_ne_last hp, one_mul] at h
        rw [← h]
        exact hxi p q
    · obtain ⟨p, rfl⟩ := (finRotate (m + 1)).surjective r
      have h := hent p q
      by_cases hp : p = Fin.last m
      · subst hp
        rw [finRotate_last] at hqr
        exact absurd hqr (Fin.not_lt_zero q)
      · rw [rotationWeight_of_ne_last hp, one_mul] at h
        rw [← h]
        have hr : ((finRotate (m + 1) p : Fin (m + 1)) : ℕ) = p + 1 := coe_finRotate_of_ne_last hp
        have hq := Fin.lt_def.mp hqr
        rw [hr] at hq
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with h' | h'
        · exact hxl p q (Fin.lt_def.mpr h')
        · have hqp : q = p := Fin.ext h'
          subst hqp
          exact hxT q (Finset.mem_univ _)
  · rintro ⟨hyi, hyl, hyd, -⟩
    refine ⟨fun p q => ?_, fun p q hqp => ?_, hdet_iff.mpr hyd, fun j _ => ?_⟩
    · rw [Units.val_mul, hent, map_mul]
      exact mul_le_one' (val_rotationWeight_le_one p) (hyi _ _)
    · rw [Units.val_mul, hent]
      by_cases hp : p = Fin.last m
      · subst hp
        rw [rotationWeight_last]
        exact val_uniformizer_mul_lt_one hπ (hyi _ _)
      · rw [rotationWeight_of_ne_last hp, one_mul]
        refine hyl _ _ (Fin.lt_def.mpr ?_)
        rw [coe_finRotate_of_ne_last hp]
        have := Fin.lt_def.mp hqp
        omega
    · rw [Units.val_mul, hent]
      by_cases hj : j = Fin.last m
      · subst hj
        rw [rotationWeight_last]
        exact val_uniformizer_mul_lt_one hπ (hyi _ _)
      · rw [rotationWeight_of_ne_last hj, one_mul]
        refine hyl _ _ (Fin.lt_def.mpr ?_)
        rw [coe_finRotate_of_ne_last hj]
        omega

end Rotation

section Rep

/-- On a line, the trace of a composite is the product of the traces. -/
theorem trace_comp_of_finrank_eq_one {S : Type*} [AddCommGroup S] [Module ℂ S]
    [FiniteDimensional ℂ S] (h : Module.finrank ℂ S = 1) (A B : Module.End ℂ S) :
    LinearMap.trace ℂ S (A ∘ₗ B) = LinearMap.trace ℂ S A * LinearMap.trace ℂ S B := by
  let b := Module.finBasisOfFinrankEq ℂ S h
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b,
    LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_comp b b b]
  simp [Matrix.trace, Matrix.mul_apply]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  (μ : Measure G) [μ.IsHaarMeasure] (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)

/-- A test function whose integrated operator vanishes has zero character value. -/
theorem distribution_eq_zero_of_integratedAction_eq_zero {f : SchwartzBruhat G}
    (hf : integratedAction μ ρ hρ.1 f = 0) : Character.distribution μ ρ hρ f = 0 := by
  have hrange : LinearMap.range (integratedAction μ ρ hρ.1 f) ≤ ⊥ := by
    rintro _ ⟨v, rfl⟩
    rw [hf, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  rw [Character.distribution_eq_subspace μ ρ hρ f ⊥ hrange]
  have h0 : FiniteRankEnd.onSubspace (integratedAction μ ρ hρ.1 f) ⊥ hrange = 0 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [FiniteRankEnd.onSubspace_apply, hf]
    rfl
  rw [h0, map_zero]

/-- If an open subgroup has no nonzero fixed vector, the character vanishes on every test
function that is left invariant under it. -/
theorem distribution_eq_zero_of_left (K : OpenSubgroup G)
    (h0 : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 0) {f : SchwartzBruhat G}
    (hf : ∀ k ∈ K, ∀ x, f (k * x) = f x) : Character.distribution μ ρ hρ f = 0 := by
  have hinv : f ∈ TestFunction.biInvariant K.toSubgroup ⊥ := by
    refine ⟨fun k x => hf k k.2 x, fun l x => ?_⟩
    obtain ⟨l, hl⟩ := l
    rw [Subgroup.mem_bot] at hl
    subst hl
    rw [mul_one]
  let := hρ.2 K
  have hz : ∀ y : fixedVectors ρ K.toSubgroup, y = 0 := finrank_zero_iff_forall_zero.mp h0
  apply distribution_eq_zero_of_integratedAction_eq_zero μ ρ hρ
  apply LinearMap.ext
  intro v
  exact congrArg Subtype.val (hz ⟨_, integratedAction_mem_fixedVectors μ ρ hρ.1 hinv v⟩)

/-- If a compact open subgroup has no nonzero fixed vector, the character vanishes on every
test function that is right invariant under it. -/
theorem distribution_eq_zero_of_right (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (h0 : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 0) {f : SchwartzBruhat G}
    (hf : ∀ k ∈ K, ∀ x, f (x * k) = f x) : Character.distribution μ ρ hρ f = 0 := by
  let := hρ.2 K
  have hz : ∀ y : fixedVectors ρ K.toSubgroup, y = 0 := finrank_zero_iff_forall_zero.mp h0
  let e := TestFunction.inversion
    (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ K hK))
  have hinv : e ∈ TestFunction.biInvariant K.toSubgroup ⊥ := by
    refine ⟨fun k x => ?_, fun l x => ?_⟩
    · change (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ K hK))
          ((k : G) * x)⁻¹ =
        (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ K hK)) x⁻¹
      rw [_root_.mul_inv_rev]
      exact (HeckeAlgebra.normalizedIndicator_mem_biInvariant μ K hK).2
        ⟨(k : G)⁻¹, K.inv_mem k.2⟩ x⁻¹
    · obtain ⟨l, hl⟩ := l
      rw [Subgroup.mem_bot] at hl
      subst hl
      rw [mul_one]
  apply distribution_eq_zero_of_integratedAction_eq_zero μ ρ hρ
  apply LinearMap.ext
  intro v
  have hzv : integratedAction μ ρ hρ.1 (TestFunction.inversion
      (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ K hK))) v = 0 :=
    congrArg Subtype.val (hz ⟨_, integratedAction_mem_fixedVectors μ ρ hρ.1 hinv v⟩)
  rw [← HarmonicAnalysis.Distribution.RenardEssentialProducts.convolution_normalizedIndicator_of_right
    μ K hK f hf, integratedAction_convolution, hzv, map_zero, LinearMap.zero_apply]

/-- Let `K` be an open subgroup whose fixed space is a line and `ζ` normalize `K`. For a test
function `f` left invariant under `K`, the character at the left translate of `f` by `ζ` is the
character at the translate of the normalized indicator of `K` times the character at `f`. -/
theorem distribution_leftTranslate_of_finrank_eq_one (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) (hfin : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)
    {ζ : G} (hζ : ζ ∈ Subgroup.normalizer (K.toSubgroup : Set G)) {f : SchwartzBruhat G}
    (hf : ∀ k ∈ K, ∀ x, f (k * x) = f x) :
    Character.distribution μ ρ hρ (TestFunction.leftTranslate ζ f) =
      Character.distribution μ ρ hρ (TestFunction.leftTranslate ζ
        (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ K hK))) *
      Character.distribution μ ρ hρ f := by
  let := hρ.2 K
  let S := fixedVectors ρ K.toSubgroup
  have hZ : ∀ v ∈ S, ρ ζ v ∈ S := fun v hv =>
    Jacquet.apply_mem_fixedVectors_of_mem_normalizer ρ K.toSubgroup hζ hv
  let Z : Module.End ℂ S := (ρ ζ).restrict hZ
  have key : ∀ g : SchwartzBruhat G, LinearMap.range (integratedAction μ ρ hρ.1 g) ≤ S →
      Character.distribution μ ρ hρ (TestFunction.leftTranslate ζ g) =
        LinearMap.trace ℂ S Z * Character.distribution μ ρ hρ g := by
    intro g h1
    have h2 : LinearMap.range (integratedAction μ ρ hρ.1 (TestFunction.leftTranslate ζ g)) ≤ S := by
      rintro _ ⟨v, rfl⟩
      rw [integratedAction_leftTranslate]
      exact hZ _ (h1 ⟨v, rfl⟩)
    rw [Character.distribution_eq_subspace μ ρ hρ _ S h2,
      Character.distribution_eq_subspace μ ρ hρ g S h1]
    have hcomp : FiniteRankEnd.onSubspace (integratedAction μ ρ hρ.1
        (TestFunction.leftTranslate ζ g)) S h2 =
        Z ∘ₗ FiniteRankEnd.onSubspace (integratedAction μ ρ hρ.1 g) S h1 := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      rw [FiniteRankEnd.onSubspace_apply, integratedAction_leftTranslate]
      rfl
    rw [hcomp, trace_comp_of_finrank_eq_one hfin]
  have hfK : f ∈ TestFunction.biInvariant K.toSubgroup ⊥ := by
    refine ⟨fun k x => hf k k.2 x, fun l x => ?_⟩
    obtain ⟨l, hl⟩ := l
    rw [Subgroup.mem_bot] at hl
    subst hl
    rw [mul_one]
  have heK := HeckeAlgebra.normalizedIndicator_mem_biInvariant μ K hK
  have h1e : LinearMap.range (integratedAction μ ρ hρ.1
      (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ K hK))) ≤ S :=
    integratedAction_range_le_fixedVectors μ ρ hρ.1 heK
  have hone : Character.distribution μ ρ hρ
      (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ K hK)) = 1 := by
    rw [Character.distribution_eq_subspace μ ρ hρ _ S h1e]
    have hid : FiniteRankEnd.onSubspace (integratedAction μ ρ hρ.1
        (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ K hK))) S h1e =
        LinearMap.id := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      rw [FiniteRankEnd.onSubspace_apply]
      exact heckeAction_normalizedIndicator_of_fixed μ ρ hρ.1 K hK v.2
    rw [hid, LinearMap.trace_id, hfin]
    simp
  rw [key f (integratedAction_range_le_fixedVectors μ ρ hρ.1 hfK), key _ h1e, hone, mul_one]

end Rep

section Topology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)

open scoped Pointwise in
/-- A set stable under right multiplication by an open subgroup is clopen. -/
theorem isClopen_of_mul_mem {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : OpenSubgroup G) (S : Set G) (h : ∀ x ∈ S, ∀ k ∈ H, x * k ∈ S) : IsClopen S := by
  have hopen : ∀ T : Set G, (∀ x ∈ T, ∀ k ∈ H, x * k ∈ T) → IsOpen T := by
    intro T hT
    have hTH : T * (H : Set G) = T := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, k, hk, rfl⟩
        exact hT x hx k hk
      · intro x hx
        exact ⟨x, hx, 1, H.one_mem, mul_one x⟩
    rw [← hTH]
    exact H.isOpen.mul_left
  refine ⟨?_, hopen S h⟩
  rw [← isOpen_compl_iff]
  refine hopen _ fun x hx k hk hxk => hx ?_
  have := h _ hxk k⁻¹ (H.inv_mem hk)
  rwa [mul_inv_cancel_right] at this

include hπ in
theorem isClopen_slice (a : ℤ) (T : Finset (Fin (m + 1))) :
    IsClopen (slice π a T : Set (GeneralLinear (m + 1) F)) :=
  isClopen_of_mul_mem (rotationParahoric hπ (BlockShape.singletons (m + 1))) _
    fun x hx k hk => mul_mem_slice_iwahori_right π a T k hk x hx

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem slice_subset_empty (a : ℤ) (T : Finset (Fin (m + 1))) :
    slice π a T ⊆ slice π a (∅ : Finset (Fin (m + 1))) :=
  fun _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3, fun j hj => by simp at hj⟩

/-- The characteristic function of a compact slice, as a test function. -/
def sliceFun (a : ℤ) (T : Finset (Fin (m + 1)))
    (hc : IsCompact (slice π a T : Set (GeneralLinear (m + 1) F))) :
    SchwartzBruhat (GeneralLinear (m + 1) F) :=
  TestFunction.characteristic (isClopen_slice hπ a T) hc

open Classical in
theorem sliceFun_apply (a : ℤ) (T : Finset (Fin (m + 1)))
    (hc : IsCompact (slice π a T : Set (GeneralLinear (m + 1) F))) (x : GeneralLinear (m + 1) F) :
    sliceFun hπ a T hc x = if x ∈ slice π a T then 1 else 0 := by
  simp [sliceFun, Set.indicator_apply]

/-- A finite set of indices that is neither empty nor everything has a boundary between two
adjacent indices. -/
theorem exists_boundary {T : Finset (Fin (m + 1))} (h0 : T ≠ ∅) (h1 : T ≠ Finset.univ) :
    ∃ i : Fin m, (Fin.castSucc i ∈ T ∧ Fin.succ i ∉ T) ∨ (Fin.castSucc i ∉ T ∧ Fin.succ i ∈ T) := by
  by_contra hcon
  have hstep : ∀ i : Fin m, (Fin.castSucc i ∈ T ↔ Fin.succ i ∈ T) := fun i => by
    by_contra hne
    exact hcon ⟨i, by tauto⟩
  have hall : ∀ k (hk : k < m + 1), ((⟨k, hk⟩ : Fin (m + 1)) ∈ T ↔ (0 : Fin (m + 1)) ∈ T) := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have hi : (⟨k, by omega⟩ : Fin (m + 1)) ∈ T ↔ (⟨k + 1, hk⟩ : Fin (m + 1)) ∈ T :=
        hstep ⟨k, by omega⟩
      rw [← hi]
      exact ih (by omega)
  by_cases h00 : (0 : Fin (m + 1)) ∈ T
  · apply h1
    rw [Finset.eq_univ_iff_forall]
    intro j
    exact (hall j j.2).mpr h00
  · apply h0
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    exact h00 ((hall j j.2).mp hj)

include hπ in
/-- For `a ≥ 1`, the alternating sum over `T` of the characteristic functions of the slices with
the diagonal entries of `T` in the maximal ideal vanishes: a matrix of `Lie I` all of whose
diagonal entries are units has a unit determinant. -/
theorem sum_sliceFun_eq_zero (a : ℤ) (ha : 1 ≤ a)
    (hc : ∀ T, IsCompact (slice π a T : Set (GeneralLinear (m + 1) F))) :
    ∑ T : Finset (Fin (m + 1)), ((-1 : ℂ) ^ T.card) • sliceFun hπ a T (hc T) = 0 := by
  classical
  apply Langlands.Hecke.TestFunction.ext
  intro x
  change ((∑ T : Finset (Fin (m + 1)), ((-1 : ℂ) ^ T.card) • sliceFun hπ a T (hc T) :
    SchwartzBruhat (GeneralLinear (m + 1) F)) : GeneralLinear (m + 1) F → ℂ) x = 0
  rw [Submodule.coe_sum, Finset.sum_apply]
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  change ∑ T : Finset (Fin (m + 1)), (-1 : ℂ) ^ T.card * sliceFun hπ a T (hc T) x = 0
  simp only [sliceFun_apply]
  by_cases hx : x ∈ slice π a ∅
  · obtain ⟨h1, h2, h3, -⟩ := hx
    let D := Finset.univ.filter
      (fun j => valuation F ((x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) j j) < 1)
    have hmem : ∀ T, x ∈ slice π a T ↔ T ⊆ D := fun T =>
      ⟨fun h j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2.2 j hj⟩,
        fun h => ⟨h1, h2, h3, fun j hj => (Finset.mem_filter.mp (h hj)).2⟩⟩
    simp only [hmem, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun T => T ⊆ D) = D.powerset := by
      ext T
      simp
    rw [hfilt]
    have hD : D.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hd : ∀ j, ¬ valuation F ((x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) j j) < 1 :=
        fun j hj => by
          have hjD : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          rw [hne] at hjD
          simp at hjD
      have hdet := val_det_eq_one h1 h2 hd
      rw [h3] at hdet
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
      rw [hn, zpow_natCast] at hdet
      exact (ne_of_lt (pow_lt_one' (val_uniformizer_lt_one hπ) (by omega))) hdet
    have hsum := Finset.sum_powerset_neg_one_pow_card_of_nonempty hD
    exact_mod_cast hsum
  · have hT : ∀ T, x ∉ slice π a T := fun T h => hx (slice_subset_empty a T h)
    simp [hT]

end Topology

section Aux

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)

omit [IsNonarchimedeanLocalField F] in
theorem fin_eq_castSucc {i : Fin m} (j : Fin (m + 1)) (hj : (j : ℕ) = i) :
    j = Fin.castSucc i :=
  Fin.ext (by simpa using hj)

omit [IsNonarchimedeanLocalField F] in
theorem fin_eq_succ {i : Fin m} (j : Fin (m + 1)) (hj : (j : ℕ) = i + 1) :
    j = Fin.succ i :=
  Fin.ext (by simpa using hj)

include hπ in
/-- `ζ` normalizes the Iwahori subgroup. -/
theorem iwahoriRotation_mem_normalizer :
    iwahoriRotation hπ m ∈ Subgroup.normalizer
      ((rotationParahoric hπ (BlockShape.singletons (m + 1))).toSubgroup :
        Set (GeneralLinear (m + 1) F)) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  symm
  change iwahoriRotation hπ m * g * (iwahoriRotation hπ m)⁻¹ ∈
      J0 F (blkOf (BlockShape.singletons (m + 1))) ↔
    g ∈ J0 F (blkOf (BlockShape.singletons (m + 1)))
  simpa only [pow_one] using
    iwahoriRotation_pow_conj_mem_iwahori_iff hπ (show 1 ≤ m + 1 from Nat.succ_pos m) g

include hπ in
/-- The slice of `|ϖ|^0` with no diagonal condition is the Iwahori subgroup. -/
theorem mem_slice_zero_iff (x : GeneralLinear (m + 1) F) :
    x ∈ slice π 0 (∅ : Finset (Fin (m + 1))) ↔
      x ∈ (rotationParahoric hπ (BlockShape.singletons (m + 1)) :
        Set (GeneralLinear (m + 1) F)) := by
  constructor
  · rintro ⟨hxi, hxl, hxd, -⟩
    rw [zpow_zero] at hxd
    exact (CyclicInductionLieParahoricShift.mem_J0_iff_inOrd x hxd).mpr
      ((inOrd_singletons_iff _).mpr ⟨hxi, hxl⟩)
  · intro hx
    have hx' : x ∈ J0 F (blkOf (BlockShape.singletons (m + 1))) := hx
    obtain ⟨hxi, hxl⟩ := (inOrd_singletons_iff _).mp hx'.1
    exact ⟨hxi, hxl, by rw [zpow_zero]; exact valuation_det_of_mem_J0 hx',
      fun j hj => by simp at hj⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hπ in
/-- For `a < 0` the slice is empty: an integral matrix has a determinant of valuation at most
one. -/
theorem slice_eq_empty_of_neg (a : ℤ) (ha : a < 0) (T : Finset (Fin (m + 1))) :
    slice π a T = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨hxi, -, hxd, -⟩
  have hle : valuation F (π : F) ^ a ≤ 1 := hxd ▸ val_det_le_one hxi
  have hlt : valuation F (π : F) ^ (-a) < 1 := by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -a by omega)
    rw [hn, zpow_natCast]
    exact pow_lt_one' (val_uniformizer_lt_one hπ) (by omega)
  have h1 : valuation F (π : F) ^ a * valuation F (π : F) ^ (-a) = 1 := by
    rw [← zpow_add₀ (val_ne_zero_uniformizer hπ), add_neg_cancel, zpow_zero]
  have h2 : valuation F (π : F) ^ a * valuation F (π : F) ^ (-a) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt
  exact (ne_of_lt h2) h1

end Aux

section Main

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)
  [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
  [T2Space (GeneralLinear (m + 1) F)] [LocallyCompactSpace (GeneralLinear (m + 1) F)]
  [TotallyDisconnectedSpace (GeneralLinear (m + 1) F)]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (m + 1) F) V) (hρ : IsAdmissible ρ)
  (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure]

include hπ in
/-- If `T` is neither empty nor everything, the character vanishes at the characteristic
function of the slice of `T`: the slice is invariant on one side under the parahoric subgroup
of a block shape `adjShape i`, which has no nonzero fixed vector. -/
theorem distribution_sliceFun_eq_zero
    (hB : ∀ B : BlockShape (m + 1), B ≠ BlockShape.singletons (m + 1) →
      Module.finrank ℂ (fixedVectors ρ (rotationParahoric hπ B).toSubgroup) = 0)
    (a : ℤ) (T : Finset (Fin (m + 1))) (h0 : T ≠ ∅) (h1 : T ≠ Finset.univ)
    (hc : IsCompact (slice π a T : Set (GeneralLinear (m + 1) F))) :
    Character.distribution μ ρ hρ (sliceFun hπ a T hc) = 0 := by
  obtain ⟨i, ⟨hi, hi'⟩ | ⟨hi, hi'⟩⟩ := exists_boundary h0 h1
  · have hS := mul_mem_slice_left π a i (T := T)
      (fun j hj => by rw [fin_eq_castSucc j hj]; exact hi)
      (fun j hj => by rw [fin_eq_succ j hj]; exact hi')
    apply distribution_eq_zero_of_left μ ρ hρ (rotationParahoric hπ (adjShape i))
      (hB _ (adjShape_ne_singletons i))
    intro k hk x
    rw [sliceFun_apply, sliceFun_apply]
    have hiff := mul_mem_iff_of_left hS hk x
    by_cases hx : x ∈ slice π a T
    · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx]
  · have hS := mul_mem_slice_right π a i (T := T)
      (fun j hj => by rw [fin_eq_castSucc j hj]; exact hi)
      (fun j hj => by rw [fin_eq_succ j hj]; exact hi')
    apply distribution_eq_zero_of_right μ ρ hρ (rotationParahoric hπ (adjShape i))
      (isCompact_rotationParahoric hπ _) (hB _ (adjShape_ne_singletons i))
    intro k hk x
    rw [sliceFun_apply, sliceFun_apply]
    have hiff := mul_mem_iff_of_right hS hk x
    by_cases hx : x ∈ slice π a T
    · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx]

include hπ in
/-- The slice of `|ϖ|^{a+1}` with the whole diagonal in the maximal ideal is the left translate
by `ζ` of the slice of `|ϖ|^a`, so its character value is `(-1)^m` times that of the latter. -/
theorem distribution_sliceFun_univ
    (hI : Module.finrank ℂ (fixedVectors ρ
      (rotationParahoric hπ (BlockShape.singletons (m + 1))).toSubgroup) = 1)
    (hζ : Character.distribution μ ρ hρ
      (normalizedRotationTest hπ (BlockShape.singletons (m + 1)) μ 1) = (-1) ^ m)
    (a : ℤ) (hc : IsCompact (slice π (a + 1) Finset.univ : Set (GeneralLinear (m + 1) F)))
    (hc' : IsCompact (slice π a ∅ : Set (GeneralLinear (m + 1) F))) :
    Character.distribution μ ρ hρ (sliceFun hπ (a + 1) Finset.univ hc) =
      (-1) ^ m * Character.distribution μ ρ hρ (sliceFun hπ a ∅ hc') := by
  have heq : sliceFun hπ (a + 1) Finset.univ hc =
      TestFunction.leftTranslate (iwahoriRotation hπ m) (sliceFun hπ a ∅ hc') := by
    apply Langlands.Hecke.TestFunction.ext
    intro x
    rw [TestFunction.leftTranslate_apply, sliceFun_apply, sliceFun_apply]
    have hiff := iwahoriRotation_mul_mem_slice_iff hπ (a + 1) ((iwahoriRotation hπ m)⁻¹ * x)
    rw [mul_inv_cancel_left, add_sub_cancel_right] at hiff
    by_cases hx : x ∈ slice π (a + 1) Finset.univ
    · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx)]
    · rw [ite_eq_right hx, ite_eq_right (mt hiff.mpr hx)]
  have hS := mul_mem_slice_iwahori_left (m := m) π a
  rw [heq, distribution_leftTranslate_of_finrank_eq_one μ ρ hρ _
    (isCompact_rotationParahoric hπ _) hI (iwahoriRotation_mem_normalizer hπ) ?_]
  · have hnt : normalizedRotationTest hπ (BlockShape.singletons (m + 1)) μ 1 =
        TestFunction.leftTranslate (iwahoriRotation hπ m)
          (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ
            (rotationParahoric hπ (BlockShape.singletons (m + 1)))
            (isCompact_rotationParahoric hπ _))) := by
      simp only [normalizedRotationTest, zpow_one]
    rw [← hnt, hζ]
  · intro k hk x
    rw [sliceFun_apply, sliceFun_apply]
    have hiff := mul_mem_iff_of_left hS hk x
    by_cases hx : x ∈ slice π a ∅
    · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx]

include hπ in
/-- For `a ≥ 0` the character takes the value `mes(I)` at the characteristic function of the
slice of `|ϖ|^a` with no diagonal condition. -/
theorem distribution_sliceFun_empty
    (hI : Module.finrank ℂ (fixedVectors ρ
      (rotationParahoric hπ (BlockShape.singletons (m + 1))).toSubgroup) = 1)
    (hB : ∀ B : BlockShape (m + 1), B ≠ BlockShape.singletons (m + 1) →
      Module.finrank ℂ (fixedVectors ρ (rotationParahoric hπ B).toSubgroup) = 0)
    (hζ : Character.distribution μ ρ hρ
      (normalizedRotationTest hπ (BlockShape.singletons (m + 1)) μ 1) = (-1) ^ m) (N : ℕ) :
    ∀ hc : IsCompact (slice π (N : ℤ) ∅ : Set (GeneralLinear (m + 1) F)),
      Character.distribution μ ρ hρ (sliceFun hπ (N : ℤ) ∅ hc) =
        (μ.real (rotationParahoric hπ (BlockShape.singletons (m + 1)) :
          Set (GeneralLinear (m + 1) F)) : ℂ) := by
  induction N with
  | zero =>
    intro hc
    have h : sliceFun hπ ((0 : ℕ) : ℤ) ∅ hc = TestFunction.subgroupIndicator
        (rotationParahoric hπ (BlockShape.singletons (m + 1)))
        (isCompact_rotationParahoric hπ _) := by
      apply Langlands.Hecke.TestFunction.ext
      intro x
      classical
      rw [sliceFun_apply, TestFunction.subgroupIndicator_apply, Set.indicator_apply,
        Nat.cast_zero]
      by_cases hx : x ∈ slice π 0 (∅ : Finset (Fin (m + 1)))
      · rw [ite_eq_left hx, ite_eq_left ((mem_slice_zero_iff hπ x).mp hx)]
      · rw [ite_eq_right hx, ite_eq_right (mt (mem_slice_zero_iff hπ x).mpr hx)]
    rw [h, Character.distribution_subgroupIndicator, hI, Nat.cast_one, mul_one]
  | succ N ih =>
    rw [Nat.cast_succ]
    intro hc
    have hcT : ∀ T, IsCompact (slice π ((N : ℤ) + 1) T : Set (GeneralLinear (m + 1) F)) :=
      fun T => hc.of_isClosed_subset (isClopen_slice hπ _ T).isClosed (slice_subset_empty _ T)
    have hpre : (slice π (N : ℤ) ∅ : Set (GeneralLinear (m + 1) F)) =
        (Homeomorph.mulLeft (iwahoriRotation hπ m : GeneralLinear (m + 1) F)) ⁻¹'
          slice π ((N : ℤ) + 1) Finset.univ := by
      ext y
      rw [Set.mem_preimage, Homeomorph.coe_mulLeft,
        iwahoriRotation_mul_mem_slice_iff hπ, add_sub_cancel_right]
    have hc' : IsCompact (slice π (N : ℤ) ∅ : Set (GeneralLinear (m + 1) F)) := by
      rw [hpre]
      exact (Homeomorph.mulLeft _).isCompact_preimage.mpr (hcT Finset.univ)
    have hsum := congrArg (Character.distribution μ ρ hρ)
      (sum_sliceFun_eq_zero hπ ((N : ℤ) + 1) (by omega) hcT)
    rw [map_sum, map_zero] at hsum
    simp only [map_smul, smul_eq_mul] at hsum
    have hne : (∅ : Finset (Fin (m + 1))) ≠ Finset.univ := by
      intro h
      have h0 : (0 : Fin (m + 1)) ∈ (∅ : Finset (Fin (m + 1))) := by
        rw [h]; exact Finset.mem_univ _
      simp at h0
    rw [Finset.sum_eq_add_of_mem ∅ Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) hne
      (fun T _ hT => by
        rw [distribution_sliceFun_eq_zero hπ ρ hρ μ hB _ T hT.1 hT.2, mul_zero])] at hsum
    rw [distribution_sliceFun_univ hπ ρ hρ μ hI hζ (N : ℤ) (hcT Finset.univ) hc', ih hc',
      Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hsum
    have hsq : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    linear_combination hsum + (μ.real (rotationParahoric hπ (BlockShape.singletons (m + 1)) :
      Set (GeneralLinear (m + 1) F)) : ℂ) * hsq

end Main

end IwahoriSliceTrace

open IwahoriSliceTrace

open Classical in
/-- Let `I` be the standard Iwahori subgroup of `GL_{m+1}(F)`, `ζ` the rotation that
normalizes it, and `ρ` an admissible representation whose `I`-fixed space is a line, whose
fixed spaces under the other standard parahoric subgroups are zero, and whose character takes
the value `(-1)^m` at the normalized indicator of `ζI`. Then its character at the
characteristic function of the determinant slice
`{x invertible : InOrd (blkOf I) x, |det x| = |ϖ|^a}` of the Iwahori order is `mes(I)` for
`a ≥ 0` and `0` for `a < 0`. -/
def IwahoriSliceTraceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ),
    haveI := LocalFieldTopology.generalLinear_t2Space F (m + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m + 1)
    letI : MeasurableSpace (GeneralLinear (m + 1) F) := borel _
    haveI : BorelSpace (GeneralLinear (m + 1) F) := ⟨rfl⟩
    ∀ (π : 𝒪[F]) (hπ : Irreducible π) (V : Type v) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear (m + 1) F) V) (hρ : IsAdmissible ρ)
      (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure],
    let I := BlockShape.singletons (m + 1)
    Module.finrank ℂ (fixedVectors ρ (rotationParahoric hπ I).toSubgroup) = 1 →
    (∀ B : BlockShape (m + 1), B ≠ I →
      Module.finrank ℂ (fixedVectors ρ (rotationParahoric hπ B).toSubgroup) = 0) →
    Character.distribution μ ρ hρ (normalizedRotationTest hπ I μ 1) = (-1) ^ m →
    ∀ (a : ℤ) (f : SchwartzBruhat (GeneralLinear (m + 1) F)),
      (∀ x, f x = if InOrd (blkOf I) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∧
          valuation F (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = valuation F (π : F) ^ a
        then 1 else 0) →
      Character.distribution μ ρ hρ f =
        if 0 ≤ a then (μ.real (rotationParahoric hπ I : Set (GeneralLinear (m + 1) F)) : ℂ)
        else 0

/-- The test function is the characteristic function of a slice. For `a < 0` the slice is
empty; for `a ≥ 0` the value follows by induction on `a` from the alternating sum over the
diagonal conditions. -/
theorem iwahoriSliceTrace : IwahoriSliceTraceStatement.{u, v} := by
  classical
  intro F _ _ _ _ m
  let := LocalFieldTopology.generalLinear_t2Space F (m + 1)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m + 1)
  let : MeasurableSpace (GeneralLinear (m + 1) F) := borel _
  let : BorelSpace (GeneralLinear (m + 1) F) := ⟨rfl⟩
  intro π hπ V _ _ ρ hρ μ _ I hI hB hζ a f hf
  have hmem : ∀ x : GeneralLinear (m + 1) F, x ∈ slice π a (∅ : Finset (Fin (m + 1))) ↔
      InOrd (blkOf I) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∧
        valuation F (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det =
          valuation F (π : F) ^ a := by
    intro x
    rw [inOrd_singletons_iff]
    exact ⟨fun ⟨h1, h2, h3, _⟩ => ⟨⟨h1, h2⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3, fun j hj => by simp at hj⟩⟩
  have hsub : (slice π a (∅ : Finset (Fin (m + 1))) : Set (GeneralLinear (m + 1) F)) ⊆
      tsupport (f : GeneralLinear (m + 1) F → ℂ) := by
    intro x hx
    apply subset_tsupport
    rw [Function.mem_support, hf, ite_eq_left ((hmem x).mp hx)]
    exact one_ne_zero
  have hc : IsCompact (slice π a (∅ : Finset (Fin (m + 1))) : Set (GeneralLinear (m + 1) F)) :=
    (SchwartzBruhat.hasCompactSupport f).of_isClosed_subset
      (isClopen_slice hπ a ∅).isClosed hsub
  have hfeq : f = sliceFun hπ a ∅ hc := by
    apply Langlands.Hecke.TestFunction.ext
    intro x
    rw [sliceFun_apply, hf]
    by_cases hx : x ∈ slice π a (∅ : Finset (Fin (m + 1)))
    · rw [ite_eq_left hx, ite_eq_left ((hmem x).mp hx)]
    · rw [ite_eq_right hx, ite_eq_right (mt (hmem x).mpr hx)]
  rw [hfeq]
  by_cases ha : 0 ≤ a
  · rw [ite_eq_left ha]
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    exact distribution_sliceFun_empty hπ ρ hρ μ hI hB hζ N hc
  · rw [ite_eq_right ha]
    have hzero : sliceFun hπ a ∅ hc = 0 := by
      apply Langlands.Hecke.TestFunction.ext
      intro x
      rw [sliceFun_apply, slice_eq_empty_of_neg hπ a (by omega) ∅, ite_eq_right (Set.notMem_empty x)]
      rfl
    rw [hzero, map_zero]

end Langlands.BaseChange
