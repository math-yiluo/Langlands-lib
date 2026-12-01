import Langlands.Group.GL.UpperUnipotent
import Langlands.Analysis.Local.VectorFiltrationHaarModulusProof
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearIntegralCompactProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.Group.GL.LocalFieldUpperUnipotentCompactSubgroup
import Langlands.Group.GL.AlgebraicPointTopology
import Langlands.Group.GL.SingletonBlocks

/-! # The minimal parabolic modulus of `GL_n` on upper triangular matrices -/

noncomputable section

open Matrix

namespace Langlands.BaseChange

universe u

section ColumnFiltration

variable {F : Type u} [Field F] {n : ℕ}

/-- A matrix is `c`-column filtered when it agrees with the identity matrix on and below the
diagonal and in the columns of index `< c`. -/
def IsColumnFiltered (c : ℕ) (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j : Fin n, ((j : ℕ) ≤ i ∨ (j : ℕ) < c) → A i j = (1 : Matrix (Fin n) (Fin n) F) i j

theorem IsColumnFiltered.apply_of_lt {c : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hA : IsColumnFiltered c A) {i j : Fin n} (hij : j < i) : A i j = 0 := by
  rw [hA i j (Or.inl (le_of_lt hij)), one_apply_ne (ne_of_gt hij)]

/-- In a product `A * B` of a `c`-column filtered matrix `A` and an upper triangular matrix `B`,
the entries on and below the diagonal and in the columns of index `< c` are those of `B`. -/
theorem IsColumnFiltered.mul_apply_of_le {c : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    (hA : IsColumnFiltered c A) (hB : ∀ k j : Fin n, j < k → B k j = 0) {i j : Fin n}
    (hij : (j : ℕ) ≤ i ∨ (j : ℕ) < c) : (A * B) i j = B i j := by
  rw [mul_apply, Fintype.sum_eq_single i]
  · rw [hA i i (Or.inl le_rfl), one_apply_eq, one_mul]
  · intro k hki
    by_cases hk : (k : ℕ) ≤ i ∨ (k : ℕ) < c
    · rw [hA i k hk, one_apply_ne (Ne.symm hki), zero_mul]
    · push Not at hk
      have hjk : j < k := by
        rw [Fin.lt_def]
        rcases hij with h | h <;> omega
      rw [hB k j hjk, mul_zero]

/-- In a product of two `c`-column filtered matrices, the entries of the column `c` above the
diagonal add. -/
theorem IsColumnFiltered.mul_apply_column {c : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    (hA : IsColumnFiltered c A) (hB : IsColumnFiltered c B) {i j : Fin n}
    (hi : (i : ℕ) < c) (hj : (j : ℕ) = c) : (A * B) i j = A i j + B i j := by
  have hij : i ≠ j := fun h => by rw [h] at hi; omega
  rw [mul_apply, Fintype.sum_eq_add i j hij]
  · rw [hA i i (Or.inl le_rfl), one_apply_eq, one_mul, hB j j (Or.inl le_rfl), one_apply_eq,
      mul_one, add_comm]
  · rintro k ⟨hki, hkj⟩
    by_cases hk : (k : ℕ) ≤ i ∨ (k : ℕ) < c
    · rw [hA i k hk, one_apply_ne (Ne.symm hki), zero_mul]
    · push Not at hk
      have hjk : j < k := by
        rw [Fin.lt_def]
        have : (k : ℕ) ≠ j := fun h => hkj (Fin.ext h)
        omega
      rw [hB.apply_of_lt hjk, mul_zero]

theorem IsColumnFiltered.isUpperTriangular {c : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hA : IsColumnFiltered c A) : A.IsUpperTriangular := fun _ _ hij => hA.apply_of_lt hij

theorem IsColumnFiltered.mono {c c' : ℕ} (h : c' ≤ c) {A : Matrix (Fin n) (Fin n) F}
    (hA : IsColumnFiltered c A) : IsColumnFiltered c' A := fun i j hij =>
  hA i j (hij.imp_right fun hj => lt_of_lt_of_le hj h)

variable (F n)

/-- The column filtration of the upper unitriangular group: the invertible matrices agreeing with
the identity on and below the diagonal and in the columns of index `< c`. -/
def columnFiltration (c : ℕ) : Subgroup (GeneralLinear n F) where
  carrier := {g | IsColumnFiltered c (g : Matrix (Fin n) (Fin n) F)}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := by
    intro g h hg hh i j hij
    change ((g : Matrix (Fin n) (Fin n) F) * h) i j = _
    rw [hg.mul_apply_of_le (fun k j hjk => hh.apply_of_lt hjk) hij, hh i j hij]
  inv_mem' := by
    intro g hg i j hij
    have hgU : g ∈ GeneralLinear.upperUnipotent n F :=
      ⟨hg.isUpperTriangular, fun i => by
        change (g : Matrix (Fin n) (Fin n) F) i i = 1
        rw [hg i i (Or.inl le_rfl), one_apply_eq]⟩
    have hU := (GeneralLinear.upperUnipotent n F).inv_mem hgU
    have h1 := hg.mul_apply_of_le (B := ((g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F))
      (fun k j hjk => hU.1 hjk) hij
    rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one] at h1
    exact h1.symm

variable {F n}

theorem mem_columnFiltration {c : ℕ} {g : GeneralLinear n F} :
    g ∈ columnFiltration F n c ↔ IsColumnFiltered c (g : Matrix (Fin n) (Fin n) F) :=
  Iff.rfl

variable (F n)

theorem columnFiltration_zero : columnFiltration F n 0 = GeneralLinear.upperUnipotent n F := by
  ext g
  constructor
  · intro hg
    exact ⟨hg.isUpperTriangular, fun i => by
      change (g : Matrix (Fin n) (Fin n) F) i i = 1
      rw [hg i i (Or.inl le_rfl), one_apply_eq]⟩
  · rintro ⟨hT, hd⟩ i j hij
    rcases hij with h | h
    · rcases (Fin.le_iff_val_le_val.mpr h).lt_or_eq with h | h
      · rw [hT h, one_apply_ne (ne_of_gt h)]
      · rw [h, one_apply_eq]
        exact hd i
    · omega

theorem columnFiltration_n : columnFiltration F n n = ⊥ := by
  ext g
  rw [Subgroup.mem_bot]
  constructor
  · intro hg
    apply Units.ext
    ext i j
    exact hg i j (Or.inr j.2)
  · rintro rfl
    exact (columnFiltration F n n).one_mem

theorem columnFiltration_succ_le (c : ℕ) : columnFiltration F n (c + 1) ≤ columnFiltration F n c :=
  fun _ hg => IsColumnFiltered.mono (Nat.le_succ c) hg

end ColumnFiltration

section ColumnEntries

variable {F : Type u} [Field F] {n : ℕ}

/-- The entries of the column `c` above the diagonal (zero when `n ≤ c`). -/
def columnEntries (c : ℕ) (A : Matrix (Fin n) (Fin n) F) : Fin c → F :=
  fun i => if h : c < n then A ⟨i, i.2.trans h⟩ ⟨c, h⟩ else 0

theorem columnEntries_mul {c : ℕ} {A B : Matrix (Fin n) (Fin n) F} (hA : IsColumnFiltered c A)
    (hB : IsColumnFiltered c B) : columnEntries c (A * B) = columnEntries c A + columnEntries c B := by
  funext i
  simp only [columnEntries, Pi.add_apply]
  split_ifs with h
  · exact hA.mul_apply_column hB i.2 rfl
  · rw [add_zero]

theorem columnEntries_eq_zero_iff {c : ℕ} {A : Matrix (Fin n) (Fin n) F} (hc : c < n)
    (hA : IsColumnFiltered c A) : columnEntries c A = 0 ↔ IsColumnFiltered (c + 1) A := by
  constructor
  · intro h i j hij
    by_cases h' : (j : ℕ) ≤ i ∨ (j : ℕ) < c
    · exact hA i j h'
    · push Not at h'
      have hj : (j : ℕ) = c := by omega
      have hi : (i : ℕ) < c := by omega
      have h1 := congrFun h ⟨i, hi⟩
      simp only [columnEntries, dite_eq_left hc, Pi.zero_apply] at h1
      have hjc : j = ⟨c, hc⟩ := Fin.ext hj
      have hij' : i ≠ j := fun h => by rw [h] at hi; omega
      rw [one_apply_ne hij', hjc]
      exact h1
  · intro h
    funext i
    simp only [columnEntries, dite_eq_left hc, Pi.zero_apply]
    rw [h _ _ (Or.inr (by simp)), one_apply_ne]
    intro h'
    have := congrArg Fin.val h'
    simp at this
    omega

/-- The nilpotent matrix whose column `c` above the diagonal is `w`, all other entries zero. -/
def columnNilpotent (n c : ℕ) (w : Fin c → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun a b => if h : (b : ℕ) = c ∧ (a : ℕ) < c then w ⟨a, h.2⟩ else 0

theorem columnNilpotent_mul (c : ℕ) (w w' : Fin c → F) :
    columnNilpotent n c w * columnNilpotent n c w' = 0 := by
  ext a b
  rw [mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [columnNilpotent, of_apply]
  by_cases hk : (k : ℕ) = c
  · have h' : ¬((b : ℕ) = c ∧ (k : ℕ) < c) := fun h => by omega
    rw [dite_eq_right h', mul_zero]
  · rw [dite_eq_right (fun h => hk h.1), zero_mul]

theorem columnNilpotent_neg (c : ℕ) (w : Fin c → F) :
    columnNilpotent n c (-w) = -columnNilpotent n c w := by
  ext a b
  simp only [columnNilpotent, of_apply, Matrix.neg_apply, Pi.neg_apply]
  by_cases h : (b : ℕ) = c ∧ (a : ℕ) < c
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, neg_zero]

theorem continuous_columnNilpotent [TopologicalSpace F] [IsTopologicalRing F] (c : ℕ) :
    Continuous fun w : Fin c → F => columnNilpotent n c w := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  by_cases h : (b : ℕ) = c ∧ (a : ℕ) < c
  · simp only [columnNilpotent, of_apply, dite_eq_left h]
    exact continuous_apply _
  · simp only [columnNilpotent, of_apply, dite_eq_right h]
    exact continuous_const

variable (n) in
/-- The unipotent matrix `1 + columnNilpotent n c w`, with inverse `1 + columnNilpotent n c (-w)`. -/
def columnUnipotent (c : ℕ) (w : Fin c → F) : GeneralLinear n F where
  val := 1 + columnNilpotent n c w
  inv := 1 + columnNilpotent n c (-w)
  val_inv := by
    rw [add_mul, one_mul, mul_add, mul_one, columnNilpotent_mul, columnNilpotent_neg]
    abel
  inv_val := by
    rw [add_mul, one_mul, mul_add, mul_one, columnNilpotent_mul, columnNilpotent_neg]
    abel

theorem columnUnipotent_val (c : ℕ) (w : Fin c → F) :
    ((columnUnipotent n c w : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) =
      1 + columnNilpotent n c w := rfl

theorem columnUnipotent_mem (c : ℕ) (w : Fin c → F) :
    columnUnipotent n c w ∈ columnFiltration F n c := by
  intro i j hij
  rw [columnUnipotent_val, Matrix.add_apply, add_eq_left]
  simp only [columnNilpotent, of_apply]
  rw [dite_eq_right]
  rintro ⟨h1, h2⟩
  omega

theorem columnEntries_columnUnipotent {c : ℕ} (hc : c < n) (w : Fin c → F) :
    columnEntries c ((columnUnipotent n c w : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) =
      w := by
  funext i
  simp only [columnEntries, dite_eq_left hc, columnUnipotent_val, Matrix.add_apply, columnNilpotent,
    of_apply]
  rw [dite_eq_left ⟨trivial, i.2⟩, one_apply_ne, zero_add]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem columnUnipotent_zero (c : ℕ) : columnUnipotent n c (0 : Fin c → F) = 1 := by
  apply Units.ext
  rw [columnUnipotent_val]
  have : columnNilpotent n c (0 : Fin c → F) = 0 := by
    ext a b
    simp only [columnNilpotent, of_apply, Pi.zero_apply, Matrix.zero_apply]
    split_ifs <;> rfl
  rw [this, add_zero]
  rfl

theorem continuous_columnUnipotent [TopologicalSpace F] [IsTopologicalRing F] (c : ℕ) :
    Continuous fun w : Fin c → F => columnUnipotent n c w := by
  rw [Units.continuous_iff]
  constructor
  · exact continuous_const.add (continuous_columnNilpotent c)
  · exact continuous_const.add ((continuous_columnNilpotent c).comp continuous_neg)

variable (n) in
/-- The invertible diagonal matrix with diagonal entries `d k`. -/
def diagonalUnit (d : ℕ → Fˣ) : GeneralLinear n F where
  val := diagonal fun k : Fin n => (d k : F)
  inv := diagonal fun k : Fin n => (((d k)⁻¹ : Fˣ) : F)
  val_inv := by
    rw [diagonal_mul_diagonal]
    simp
  inv_val := by
    rw [diagonal_mul_diagonal]
    simp

/-- The weights `d i / d c` (`i < c`) by which conjugation by `diagonalUnit n d` scales the
entries of the column `c` above the diagonal. -/
def columnWeight (d : ℕ → Fˣ) (c : ℕ) (i : Fin c) : Fˣ := d i * (d c)⁻¹

/-- The diagonal automorphism of `F^c` with entries `columnWeight d c`. -/
def columnScaling (d : ℕ → Fˣ) (c : ℕ) : (Fin c → F) ≃ₗ[F] (Fin c → F) :=
  Matrix.toLin'OfInv (M := diagonal fun i => (((columnWeight d c i)⁻¹ : Fˣ) : F))
    (M' := diagonal fun i => ((columnWeight d c i : Fˣ) : F))
    (by rw [diagonal_mul_diagonal]; simp)
    (by rw [diagonal_mul_diagonal]; simp)

theorem columnScaling_apply (d : ℕ → Fˣ) (c : ℕ) (w : Fin c → F) :
    columnScaling d c w = fun i => ((columnWeight d c i : Fˣ) : F) * w i := by
  funext i
  simp [columnScaling, Matrix.toLin'_apply, mulVec_diagonal]

theorem coe_det_columnScaling (d : ℕ → Fˣ) (c : ℕ) :
    ((LinearEquiv.det (columnScaling d c) : Fˣ) : F) =
      ∏ i : Fin c, ((columnWeight d c i : Fˣ) : F) := by
  rw [LinearEquiv.coe_det]
  change LinearMap.det (Matrix.toLin' (diagonal fun i => ((columnWeight d c i : Fˣ) : F))) = _
  rw [LinearMap.det_toLin', det_diagonal]

/-- The diagonal entries of a square matrix, indexed by `ℕ` and extended by `1`. -/
def diagonalEntry (A : Matrix (Fin n) (Fin n) F) (k : ℕ) : F :=
  if h : k < n then A ⟨k, h⟩ ⟨k, h⟩ else 1

theorem diagonalEntry_ne_zero {g : GeneralLinear n F}
    (hg : (g : Matrix (Fin n) (Fin n) F).IsUpperTriangular) (k : ℕ) :
    diagonalEntry (g : Matrix (Fin n) (Fin n) F) k ≠ 0 := by
  unfold diagonalEntry
  split_ifs with h
  · have hdet : (g : Matrix (Fin n) (Fin n) F).det ≠ 0 :=
      (Matrix.isUnits_det_units g).ne_zero
    rw [Matrix.det_of_isUpperTriangular hg] at hdet
    exact Finset.prod_ne_zero_iff.mp hdet ⟨k, h⟩ (Finset.mem_univ _)
  · exact one_ne_zero

/-- An invertible upper triangular matrix divided on the right by its diagonal part is upper
unitriangular. -/
theorem mul_inv_diagonalUnit_mem_upperUnipotent {g : GeneralLinear n F} {d : ℕ → Fˣ}
    (hg : (g : Matrix (Fin n) (Fin n) F).IsUpperTriangular)
    (hd : ∀ k, (d k : F) = diagonalEntry (g : Matrix (Fin n) (Fin n) F) k) :
    g * (diagonalUnit n d)⁻¹ ∈ GeneralLinear.upperUnipotent n F := by
  have happ : ∀ i j : Fin n, ((g * (diagonalUnit n d)⁻¹ : GeneralLinear n F) :
      Matrix (Fin n) (Fin n) F) i j = (g : Matrix (Fin n) (Fin n) F) i j * (((d j)⁻¹ : Fˣ) : F) := by
    intro i j
    change ((g : Matrix (Fin n) (Fin n) F) * diagonal fun k : Fin n => (((d k)⁻¹ : Fˣ) : F)) i j = _
    rw [mul_diagonal]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [happ, hg hij, zero_mul]
  · change ((g * (diagonalUnit n d)⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) i i = 1
    have hdi : (d i : F) = (g : Matrix (Fin n) (Fin n) F) i i := by
      rw [hd, diagonalEntry, dite_eq_left i.2]
    rw [happ, Units.val_inv_eq_inv_val, ← hdi, mul_inv_cancel₀ (d i).ne_zero]

theorem diagonalUnit_conj_apply (d : ℕ → Fˣ) (g : GeneralLinear n F) (i j : Fin n) :
    ((diagonalUnit n d * g * (diagonalUnit n d)⁻¹ : GeneralLinear n F) :
        Matrix (Fin n) (Fin n) F) i j =
      (d i : F) * (g : Matrix (Fin n) (Fin n) F) i j * (((d j)⁻¹ : Fˣ) : F) := by
  change (diagonal (fun k : Fin n => (d k : F)) * (g : Matrix (Fin n) (Fin n) F) *
    diagonal fun k : Fin n => (((d k)⁻¹ : Fˣ) : F)) i j = _
  rw [mul_diagonal, diagonal_mul]

theorem isColumnFiltered_diagonalUnit_conj_iff (d : ℕ → Fˣ) (g : GeneralLinear n F) (c : ℕ) :
    IsColumnFiltered c ((diagonalUnit n d * g * (diagonalUnit n d)⁻¹ : GeneralLinear n F) :
        Matrix (Fin n) (Fin n) F) ↔ IsColumnFiltered c (g : Matrix (Fin n) (Fin n) F) := by
  unfold IsColumnFiltered
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [diagonalUnit_conj_apply]
  by_cases hij : i = j
  · subst hij
    rw [one_apply_eq, mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  · rw [one_apply_ne hij]
    simp [Units.ne_zero]

theorem columnEntries_diagonalUnit_conj (d : ℕ → Fˣ) (g : GeneralLinear n F) (c : ℕ) :
    columnEntries c ((diagonalUnit n d * g * (diagonalUnit n d)⁻¹ : GeneralLinear n F) :
        Matrix (Fin n) (Fin n) F) =
      columnScaling d c (columnEntries c (g : Matrix (Fin n) (Fin n) F)) := by
  rw [columnScaling_apply]
  funext i
  simp only [columnEntries]
  split_ifs with h
  · rw [diagonalUnit_conj_apply, columnWeight, Units.val_mul]
    ring
  · rw [mul_zero]

end ColumnEntries

section RationalPoints

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open scoped _root_.CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
  Langlands.HarishChandraSchwartz

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

local notation "𝔾" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "𝔻" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))
local notation "iD" => GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)
local notation "eG" => GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F

open GroupScheme.GeneralLinear Langlands.GeneralLinear in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem singletonRoots :
    blockSimpleRoots F (BlockShape.singletons n) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨j, hj, rfl⟩
  have h := (blockIndex_adjacent_eq_iff (BlockShape.singletons n) j).mpr
    ((BlockShape.mem_uncuts_iff _ _).mp hj)
  have hsingle (i : Fin n) : Langlands.Geometric.blockIndex (BlockShape.singletons n) i = i := by
    have hi := Langlands.Geometric.blockIndex_index (BlockShape.singletons n) i (0 : Fin 1)
    rw [BlockShape.singletons_index (n := n) i (0 : Fin 1)] at hi
    exact hi
  rw [hsingle, hsingle] at h
  exact (adjacentRootPair j).property h

variable [IsAffineHom (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom]
  [LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom]

variable {F n}

omit [LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom] in
/-- For a strictly decreasing cocharacter `ν` of the diagonal torus, the radical `U₀(F)` of the
minimal standard parabolic is the upper unitriangular group. -/
theorem mem_standardUnipotentPoints_iff (ν : cocharacterLattice 𝔻)
    (hν : StrictAnti (GroupScheme.GeneralLinear.cocharacterCoordEquiv (Fin n) F ν))
    (x : rationalPoints 𝔾) :
    x ∈ standardUnipotentPoints iD ν ∅ ↔ eG x ∈ GeneralLinear.upperUnipotent n F := by
  have hgeneric :=
    (GroupScheme.GeneralLinear.isGenericCocharacter_diagonalTorus_iff F ν).mpr hν.injective
  have hU := ((generalLinearStandardParabolic F n ν hgeneric hν).2.1
    (GeneralLinear.BlockShape.singletons n)).2.2.2.2.2
  rw [singletonRoots, ← GroupScheme.GeneralLinear.rationalPointsEquiv_toMonoidHom,
    GeneralLinear.BlockShape.singletons_unipotentSubgroup] at hU
  rw [hU]
  rfl

omit [LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom] in
/-- For a strictly decreasing cocharacter `ν` of the diagonal torus, the minimal standard
parabolic `P₀(F)` is the upper triangular group. -/
theorem mem_standardParabolicPoints_iff (ν : cocharacterLattice 𝔻)
    (hν : StrictAnti (GroupScheme.GeneralLinear.cocharacterCoordEquiv (Fin n) F ν))
    (x : rationalPoints 𝔾) :
    x ∈ standardParabolicPoints iD ν ∅ ↔
      ((eG x : GeneralLinear n F) : Matrix (Fin n) (Fin n) F).IsUpperTriangular := by
  have hgeneric :=
    (GroupScheme.GeneralLinear.isGenericCocharacter_diagonalTorus_iff F ν).mpr hν.injective
  have hP := ((generalLinearStandardParabolic F n ν hgeneric hν).2.1
    (GeneralLinear.BlockShape.singletons n)).2.2.2.1
  rw [singletonRoots, ← GroupScheme.GeneralLinear.rationalPointsEquiv_toMonoidHom] at hP
  rw [hP]
  exact GeneralLinear.BlockShape.singletons_mem_parabolic_iff F (eG x)

omit [LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom] in
/-- Every point of `U₀(F)` lies in a compact open subgroup of `U₀(F)`. -/
theorem exists_compactOpen_standardUnipotentPoints (ν : cocharacterLattice 𝔻)
    (hν : StrictAnti (GroupScheme.GeneralLinear.cocharacterCoordEquiv (Fin n) F ν))
    (u : standardUnipotentPoints iD ν ∅) :
    ∃ K : OpenSubgroup (standardUnipotentPoints iD ν ∅),
      IsCompact (K : Set (standardUnipotentPoints iD ν ∅)) ∧ u ∈ K := by
  let φ : standardUnipotentPoints iD ν ∅ ≃ₜ* GeneralLinear.upperUnipotent n F :=
    QuotientIntegration.subgroupContinuousMulEquiv eG _ _
      (fun x => (mem_standardUnipotentPoints_iff ν hν x).symm)
  obtain ⟨K, hKc, hK⟩ :=
    GeneralLinear.localFieldUpperUnipotentCompactOpenSubgroup F n {φ u} isCompact_singleton
  refine ⟨K.comap (φ : standardUnipotentPoints iD ν ∅ →* GeneralLinear.upperUnipotent n F)
    φ.continuous, ?_, hK rfl⟩
  exact φ.toHomeomorph.isCompact_preimage.mpr hKc

variable (F n) in
/-- The pullback to the rational points of the column filtration of the upper unitriangular
group. -/
def rationalColumnFiltration (c : ℕ) : Subgroup (rationalPoints 𝔾) :=
  (columnFiltration F n c).comap (eG : rationalPoints 𝔾 →* GeneralLinear n F)

omit [IsAffineHom (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom]
  [LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom] in
theorem mem_rationalColumnFiltration {c : ℕ} {x : rationalPoints 𝔾} :
    x ∈ rationalColumnFiltration F n c ↔
      IsColumnFiltered c ((eG x : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) :=
  Iff.rfl

omit [LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom] in
theorem diagonalUnit_mem_standardParabolicPoints (ν : cocharacterLattice 𝔻)
    (hν : StrictAnti (GroupScheme.GeneralLinear.cocharacterCoordEquiv (Fin n) F ν))
    (d : ℕ → Fˣ) : (eG).symm (diagonalUnit n d) ∈ standardParabolicPoints iD ν ∅ := by
  rw [mem_standardParabolicPoints_iff ν hν, ContinuousMulEquiv.apply_symm_apply]
  intro i j hij
  exact diagonal_apply_ne _ (ne_of_gt hij)

/-- **Waldspurger's `δ₀` at a diagonal point** of `GL_n(F)`: for the diagonal matrix with entries
`d 0, …, d (n - 1)`, `δ₀ = ∏_{c < n} ∏_{i < c} |d i| / |d c|`. It is computed along the column
filtration of `U₀(F)`, whose `c`-th quotient is the column `c` above the diagonal, scaled by the
conjugation with the weights `d i / d c`. -/
theorem rationalMinimalModulus_diagonalUnit (ν : cocharacterLattice 𝔻)
    (hν : StrictAnti (GroupScheme.GeneralLinear.cocharacterCoordEquiv (Fin n) F ν))
    (d : ℕ → Fˣ) :
    ((rationalMinimalModulus iD ν
        ⟨(eG).symm (diagonalUnit n d), diagonalUnit_mem_standardParabolicPoints ν hν d⟩ :
          ℝ≥0) : ℝ) =
      ∏ c ∈ Finset.range n, ∏ i ∈ Finset.range c,
        LocalField.residueNormalizedAbsoluteValue F (d i : F) /
          LocalField.residueNormalizedAbsoluteValue F (d c : F) := by
  have : T2Space (rationalPoints 𝔾) := rationalPoint_t2Space F 𝔾
  set U := standardUnipotentPoints iD ν ∅
  have hU : IsClosed (U : Set (rationalPoints 𝔾)) := isClosed_standardUnipotentPoints iD ν ∅
  set m : rationalPoints 𝔾 := (eG).symm (diagonalUnit n d) with hm_def
  have hmN : m ∈ Subgroup.normalizer (U : Set (rationalPoints 𝔾)) :=
    standardParabolicPoints_le_normalizer_standardUnipotentPoints iD ν ∅
      (diagonalUnit_mem_standardParabolicPoints ν hν d)
  have hem : eG m = diagonalUnit n d := ContinuousMulEquiv.apply_symm_apply _ _
  let Fil := rationalColumnFiltration F n
  let q : ∀ r, Fil r → Fin r → F := fun r x =>
    columnEntries r ((eG (x : rationalPoints 𝔾) : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
  have hF0 : Fil 0 = U := by
    ext x
    rw [mem_standardUnipotentPoints_iff ν hν x, ← columnFiltration_zero]
    rfl
  have hFN : Fil n = ⊥ := by
    ext x
    rw [Subgroup.mem_bot]
    change eG x ∈ columnFiltration F n n ↔ _
    rw [columnFiltration_n, Subgroup.mem_bot, map_eq_one_iff _ (eG).injective]
  have hFle : ∀ r < n, Fil (r + 1) ≤ Fil r :=
    fun r _ => Subgroup.comap_mono (columnFiltration_succ_le F n r)
  have hFg : ∀ r < n, m ∈ Subgroup.normalizer (Fil r : Set (rationalPoints 𝔾)) := by
    intro r _
    rw [Subgroup.mem_normalizer_iff]
    intro x
    change IsColumnFiltered r ((eG x : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ↔
      IsColumnFiltered r ((eG (m * x * m⁻¹) : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
    rw [map_mul, map_mul, map_inv, hem, isColumnFiltered_diagonalUnit_conj_iff]
  have hqmul : ∀ r < n, ∀ x y : Fil r, q r (x * y) = q r x + q r y := by
    intro r _ x y
    change columnEntries r ((eG ((x : rationalPoints 𝔾) * y) : GeneralLinear n F) :
      Matrix (Fin n) (Fin n) F) = _
    rw [map_mul, Units.val_mul]
    exact columnEntries_mul x.2 y.2
  have hqker : ∀ r < n, ∀ x : Fil r, q r x = 0 ↔ (x : rationalPoints 𝔾) ∈ Fil (r + 1) :=
    fun r hr x => columnEntries_eq_zero_iff hr x.2
  have hcont : Continuous fun x : rationalPoints 𝔾 =>
      ((eG x : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) :=
    Units.continuous_val.comp (eG).continuous
  have hqc : ∀ r < n, Continuous (q r) := by
    intro r hr
    refine continuous_pi fun j => ?_
    simp only [q, columnEntries, dite_eq_left hr]
    exact (((continuous_apply _).comp (continuous_apply _)).comp hcont).comp
      continuous_subtype_val
  have hsec : ∀ r, ∀ w : Fin r → F,
      (eG).symm (columnUnipotent n r w) ∈ Fil r := by
    intro r w
    change IsColumnFiltered r (((eG ((eG).symm (columnUnipotent n r w))) : GeneralLinear n F) :
      Matrix (Fin n) (Fin n) F)
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact columnUnipotent_mem r w
  have hqsec : ∀ r < n, ∀ w : Fin r → F, q r ⟨_, hsec r w⟩ = w := by
    intro r hr w
    change columnEntries r (((eG ((eG).symm (columnUnipotent n r w))) : GeneralLinear n F) :
      Matrix (Fin n) (Fin n) F) = w
    rw [ContinuousMulEquiv.apply_symm_apply, columnEntries_columnUnipotent hr]
  have hqo : ∀ r < n, IsOpenMap (q r) := by
    intro r hr V hV
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    let σ : (Fin r → F) → Fil r := fun w => x * ⟨_, hsec r (w - q r x)⟩
    have hσc : Continuous σ :=
      continuous_const.mul (Continuous.subtype_mk ((eG).symm.continuous.comp
        ((continuous_columnUnipotent r).comp (continuous_id.sub continuous_const))) _)
    have hσq : ∀ w, q r (σ w) = w := by
      intro w
      rw [hqmul r hr, hqsec r hr, add_sub_cancel]
    have hσx : σ (q r x) = x := by
      apply Subtype.ext
      change (x : rationalPoints 𝔾) * (eG).symm (columnUnipotent n r (q r x - q r x)) = x
      rw [sub_self, columnUnipotent_zero, map_one, mul_one]
    refine Filter.mem_of_superset ((hσc.isOpen_preimage V hV).mem_nhds ?_) ?_
    · change σ (q r x) ∈ V
      rw [hσx]
      exact hx
    · intro w hw
      exact ⟨σ w, hw, hσq w⟩
  have hqs : ∀ r < n, Function.Surjective (q r) :=
    fun r hr w => ⟨⟨_, hsec r w⟩, hqsec r hr w⟩
  have hqL : ∀ r < n, ∀ x y : Fil r, (y : rationalPoints 𝔾) = m * x * m⁻¹ →
      q r y = columnScaling d r (q r x) := by
    intro r _ x y hxy
    change columnEntries r ((eG (y : rationalPoints 𝔾) : GeneralLinear n F) :
      Matrix (Fin n) (Fin n) F) = _
    rw [hxy, map_mul, map_mul, map_inv, hem, columnEntries_diagonalUnit_conj]
  have hvec := HaarModulus.VectorFiltration.vectorFiltrationHaarModulus F U hU
    (exists_compactOpen_standardUnipotentPoints ν hν) ⟨m, hmN⟩ n Fil hF0 hFN hFle hFg
    (fun r => r) q hqmul hqker hqc hqo hqs (columnScaling d) hqL
  change ((HaarModulus.closedNormalizerCharacter U hU ⟨m, hmN⟩ : ℝ≥0) : ℝ) = _
  rw [hvec, NNReal.coe_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [distribHaarChar_eq_residueNormalizedAbsoluteValue, coe_det_columnScaling, map_prod,
    ← Fin.prod_univ_eq_prod_range (fun i => LocalField.residueNormalizedAbsoluteValue F (d i : F) /
      LocalField.residueNormalizedAbsoluteValue F (d c : F))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [columnWeight, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, div_eq_mul_inv]


/-- **Waldspurger's `δ₀` on `GL_n(F)`**: for `p` in the minimal standard parabolic `P₀(F)` (the
upper triangular group) with diagonal entries `t 0, …, t (n - 1)`,
`δ₀(p) = ∏_{c < n} ∏_{i < c} |t i| / |t c|`, where `|·|` is the normalized absolute value of
`F`. -/
theorem rationalMinimalModulus_apply (ν : cocharacterLattice 𝔻)
    (hν : StrictAnti (GroupScheme.GeneralLinear.cocharacterCoordEquiv (Fin n) F ν))
    (p : standardParabolicPoints iD ν ∅) :
    ((rationalMinimalModulus iD ν p : ℝ≥0) : ℝ) =
      ∏ c ∈ Finset.range n, ∏ i ∈ Finset.range c,
        LocalField.residueNormalizedAbsoluteValue F
            (diagonalEntry ((eG (p : rationalPoints 𝔾) : GeneralLinear n F) :
              Matrix (Fin n) (Fin n) F) i) /
          LocalField.residueNormalizedAbsoluteValue F
            (diagonalEntry ((eG (p : rationalPoints 𝔾) : GeneralLinear n F) :
              Matrix (Fin n) (Fin n) F) c) := by
  have hA := (mem_standardParabolicPoints_iff ν hν _).mp p.2
  let d : ℕ → Fˣ := fun k => Units.mk0 _ (diagonalEntry_ne_zero hA k)
  let m : standardParabolicPoints iD ν ∅ :=
    ⟨(eG).symm (diagonalUnit n d), diagonalUnit_mem_standardParabolicPoints ν hν d⟩
  have hu : ((p * m⁻¹ : standardParabolicPoints iD ν ∅) : rationalPoints 𝔾) ∈
      standardUnipotentPoints iD ν ∅ := by
    rw [mem_standardUnipotentPoints_iff ν hν]
    change eG ((p : rationalPoints 𝔾) * ((eG).symm (diagonalUnit n d))⁻¹) ∈ _
    rw [map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
    exact mul_inv_diagonalUnit_mem_upperUnipotent hA fun k => rfl
  obtain ⟨K, hKc, huK⟩ := exists_compactOpen_standardUnipotentPoints ν hν ⟨_, hu⟩
  have h1 := rationalMinimalModulus_eq_one_of_mem_compactOpen iD ν _ hu K hKc huK
  have hpm : p = p * m⁻¹ * m := by group
  have h2 : ((rationalMinimalModulus iD ν p : ℝ≥0) : ℝ) =
      ((rationalMinimalModulus iD ν m : ℝ≥0) : ℝ) := by
    conv_lhs => rw [hpm]
    rw [map_mul, h1, one_mul]
  rw [h2, rationalMinimalModulus_diagonalUnit ν hν d]
  rfl

end RationalPoints

end Langlands.BaseChange
