import Langlands.BaseChange.RadicalConjugationPushforwardStatement
import Langlands.Analysis.Local.TwistedConjugationFiltration
import Langlands.AllField.Representation.Parabolic.UnipotentFiniteContainment
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.GroupScheme.Dynamic.UnipotentRationalFiltration
import Langlands.BaseChange.TwistedLocalDescent.BlockDeterminant

/-! # Haar measure under the commutator map of a block unipotent radical

This module proves `RadicalConjugationPushforwardStatement` for every block shape
(`radicalConjugationPushforward`). The radical `U` is filtered by the subgroups
`distanceSubgroup B r` of elements `u` with `u - 1` vanishing at block distance at most `r`.
The entries at block distance `r + 1` are additive coordinates on each step, conjugation by
the Levi point acts on them linearly, and the general filtration theorem
`map_twistedConjugationMap_of_vectorFiltration` gives the pushforward factor. The product of
the step determinants is the determinant of `twistedUpperRadicalOperator B 1 x`, which
`inv_absolute_det_twistedUpperRadicalOperator` identifies with the factor of the statement.
See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory GeneralLinear TwistedLocalDescent
open scoped NNReal ENNReal

universe v

namespace RadicalDistance

section Algebra

variable {E : Type v} [Field E] {n : ℕ} (B : BlockShape n)

local notation "Mat" => Matrix (Fin n) (Fin n) E
local notation "G" => GeneralLinear n E
local notation "U" => B.unipotentSubgroup E

/-- A matrix vanishes at block distance at most `r`: its entry at `(a, b)` is zero unless the
block of `b` exceeds the block of `a` by more than `r`. -/
def DistanceSupported (r : ℕ) (X : Mat) : Prop :=
  ∀ a b, (B.coordinateBlock b : ℕ) ≤ B.coordinateBlock a + r → X a b = 0

theorem coordinateBlock_indexEquiv (x : B.Index) : B.coordinateBlock (B.indexEquiv x) = x.1 := by
  simp [BlockShape.coordinateBlock]

/-- Membership in the radical: `g - 1` vanishes on and below the diagonal blocks. -/
theorem mem_unipotentSubgroup_iff_distanceSupported (g : G) :
    g ∈ U ↔ DistanceSupported B 0 ((g : Mat) - 1) := by
  rw [B.mem_unipotentSubgroup_iff_sub_one_mem E E g, BlockShape.mem_upperBlocks]
  constructor
  · intro h a b hab
    obtain ⟨x, rfl⟩ := B.indexEquiv.surjective a
    obtain ⟨y, rfl⟩ := B.indexEquiv.surjective b
    apply h x y
    rw [coordinateBlock_indexEquiv, coordinateBlock_indexEquiv] at hab
    rw [not_lt, Fin.le_def]
    omega
  · intro h x y hxy
    apply h
    rw [coordinateBlock_indexEquiv, coordinateBlock_indexEquiv]
    have := Fin.le_def.mp (not_lt.mp hxy)
    omega

variable {B}

theorem DistanceSupported.mul_right {r : ℕ} {X Y : Mat} (hX : DistanceSupported B r X)
    (hY : ∀ a b, B.coordinateBlock b < B.coordinateBlock a → Y a b = 0) :
    DistanceSupported B r (X * Y) := by
  intro a c hac
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : (B.coordinateBlock b : ℕ) ≤ B.coordinateBlock a + r
  · rw [hX a b hb, zero_mul]
  · rw [hY b c (by rw [Fin.lt_def]; omega), mul_zero]

theorem DistanceSupported.mul_left {r : ℕ} {X Y : Mat} (hX : DistanceSupported B r X)
    (hY : ∀ a b, B.coordinateBlock b < B.coordinateBlock a → Y a b = 0) :
    DistanceSupported B r (Y * X) := by
  intro a c hac
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : B.coordinateBlock b < B.coordinateBlock a
  · rw [hY a b hb, zero_mul]
  · rw [hX b c (by rw [Fin.lt_def] at hb; omega), mul_zero]

theorem DistanceSupported.mul_apply_eq_zero {r : ℕ} {X Y : Mat} (hX : DistanceSupported B r X)
    (hY : DistanceSupported B r Y) {a c : Fin n}
    (hac : (B.coordinateBlock c : ℕ) ≤ B.coordinateBlock a + (2 * r + 1)) : (X * Y) a c = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : (B.coordinateBlock b : ℕ) ≤ B.coordinateBlock a + r
  · rw [hX a b hb, zero_mul]
  · rw [hY b c (by omega), mul_zero]

theorem DistanceSupported.linearAdjoint {r : ℕ} {X : Mat} (hX : DistanceSupported B r X)
    (m : B.Levi E) : DistanceSupported B r (linearAdjoint (B.leviEmbedding E m) X) := by
  intro a b hab
  apply linearAdjoint_leviEmbedding_apply_eq_zero
  intro c d hc hd
  exact hX c d (by rw [hc, hd]; exact hab)

variable (B)

/-- Elements of the radical are block upper triangular. -/
theorem apply_eq_zero_of_mem {g : G} (hg : g ∈ U) {a b : Fin n}
    (hab : B.coordinateBlock b < B.coordinateBlock a) : (g : Mat) a b = 0 := by
  have h := (mem_unipotentSubgroup_iff_distanceSupported B g).mp hg a b
    (by rw [Fin.lt_def] at hab; omega)
  have hne : a ≠ b := fun h' => by subst h'; exact lt_irrefl _ hab
  rwa [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at h

/-- The elements `g` of the radical with `g - 1` vanishing at block distance at most `r`. -/
def distanceSubgroup (r : ℕ) : Subgroup G where
  carrier := {g | g ∈ U ∧ DistanceSupported B r ((g : Mat) - 1)}
  one_mem' := ⟨(B.unipotentSubgroup E).one_mem, fun a b _ => by simp⟩
  mul_mem' := by
    rintro g h ⟨hg, hgr⟩ ⟨hh, hhr⟩
    refine ⟨(B.unipotentSubgroup E).mul_mem hg hh, ?_⟩
    have e : ((g * h : G) : Mat) - 1 = ((g : Mat) - 1) * (h : Mat) + ((h : Mat) - 1) := by
      rw [Units.val_mul, Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel]
    rw [e]
    intro a b hab
    rw [Matrix.add_apply, hgr.mul_right (fun _ _ h' => apply_eq_zero_of_mem B hh h') a b hab,
      hhr a b hab, add_zero]
  inv_mem' := by
    rintro g ⟨hg, hgr⟩
    refine ⟨(B.unipotentSubgroup E).inv_mem hg, ?_⟩
    have e : ((g⁻¹ : G) : Mat) - 1 = -(((g⁻¹ : G) : Mat) * ((g : Mat) - 1)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, neg_sub]
    rw [e]
    intro a b hab
    rw [Matrix.neg_apply,
      hgr.mul_left (fun _ _ h' => apply_eq_zero_of_mem B ((B.unipotentSubgroup E).inv_mem hg) h') a b hab, neg_zero]

theorem distanceSubgroup_zero : distanceSubgroup (E := E) B 0 = U := by
  ext g
  exact ⟨fun h => h.1, fun h => ⟨h, (mem_unipotentSubgroup_iff_distanceSupported B g).mp h⟩⟩

theorem distanceSubgroup_length : distanceSubgroup (E := E) B B.length = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨-, hg⟩
  rw [Subgroup.mem_bot]
  apply Units.ext
  ext a b
  have h := hg a b (by have := (B.coordinateBlock b).isLt; omega)
  rw [Matrix.sub_apply, sub_eq_zero] at h
  rw [h, Units.val_one]

theorem distanceSubgroup_succ_le (r : ℕ) :
    distanceSubgroup (E := E) B (r + 1) ≤ distanceSubgroup B r :=
  fun _ hg => ⟨hg.1, fun a b hab => hg.2 a b (by omega)⟩

theorem leviConj_mem_distanceSubgroup {r : ℕ} (m : B.Levi E) {g : G}
    (hg : g ∈ distanceSubgroup B r) :
    B.leviEmbedding E m * g * (B.leviEmbedding E m)⁻¹ ∈ distanceSubgroup B r := by
  have h1 : ((B.leviEmbedding E m : G) : Mat) * (((B.leviEmbedding E m)⁻¹ : G) : Mat) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e : ((B.leviEmbedding E m * g * (B.leviEmbedding E m)⁻¹ : G) : Mat) - 1 =
      linearAdjoint (B.leviEmbedding E m) ((g : Mat) - 1) := by
    rw [linearAdjoint_apply, Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, h1]
  refine ⟨?_, ?_⟩
  · rw [mem_unipotentSubgroup_iff_distanceSupported, e]
    exact ((mem_unipotentSubgroup_iff_distanceSupported B g).mp hg.1).linearAdjoint m
  · rw [e]
    exact hg.2.linearAdjoint m

/-- The inverse Levi point normalizes every step of the filtration. -/
theorem leviEmbedding_inv_mem_normalizer (x : B.Levi E) (r : ℕ) :
    B.leviEmbedding E x⁻¹ ∈ Subgroup.normalizer (distanceSubgroup (E := E) B r : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    exact leviConj_mem_distanceSubgroup B x⁻¹ hh
  · intro hh
    have := leviConj_mem_distanceSubgroup B x hh
    have e : B.leviEmbedding E x * (B.leviEmbedding E x⁻¹ * h * (B.leviEmbedding E x⁻¹)⁻¹) *
        (B.leviEmbedding E x)⁻¹ = h := by
      rw [map_inv]
      group
    rwa [e] at this

/-! ### Coordinates at a fixed block distance -/

/-- Positions strictly above the diagonal blocks. -/
abbrev UpperBlockPosition := {p : Fin n × Fin n // B.coordinateBlock p.1 < B.coordinateBlock p.2}

/-- The block distance `blk(b) - blk(a)` of an upper position `(a, b)`. -/
def blockDistance (p : UpperBlockPosition B) : ℕ :=
  (B.coordinateBlock p.1.2 : ℕ) - B.coordinateBlock p.1.1

/-- The upper positions at block distance `r + 1`. -/
abbrev Layer (r : ℕ) := {p : UpperBlockPosition B // blockDistance B p = r + 1}

/-- The number of positions at block distance `r + 1`. -/
def layerDim (r : ℕ) : ℕ := Fintype.card (Layer B r)

/-- An enumeration of the positions at block distance `r + 1`. -/
def layerEquiv (r : ℕ) : Layer B r ≃ Fin (layerDim B r) := Fintype.equivFin _

theorem layer_blocks {r : ℕ} (P : Layer B r) :
    (B.coordinateBlock P.1.1.2 : ℕ) = B.coordinateBlock P.1.1.1 + (r + 1) := by
  have h1 := P.2
  have h2 := P.1.2
  simp only [blockDistance] at h1
  rw [Fin.lt_def] at h2
  omega

theorem layer_ne {r : ℕ} (P : Layer B r) : P.1.1.1 ≠ P.1.1.2 := by
  intro h
  have := layer_blocks B P
  rw [h] at this
  omega

/-- The layer position `(a, b)`, for `blk(b) = blk(a) + r + 1`. -/
def layerOf (r : ℕ) (a b : Fin n)
    (h : (B.coordinateBlock b : ℕ) = B.coordinateBlock a + (r + 1)) : Layer B r :=
  ⟨⟨(a, b), by show B.coordinateBlock a < B.coordinateBlock b; rw [Fin.lt_def]; omega⟩,
    by show (B.coordinateBlock b : ℕ) - B.coordinateBlock a = r + 1; omega⟩

/-- The entries of a matrix group element at block distance `r + 1`. -/
def layerCoord (r : ℕ) (g : G) : Fin (layerDim B r) → E := fun j =>
  (g : Mat) ((layerEquiv B r).symm j).1.1.1 ((layerEquiv B r).symm j).1.1.2

theorem layerCoord_layerOf (r : ℕ) (g : G) (a b : Fin n)
    (h : (B.coordinateBlock b : ℕ) = B.coordinateBlock a + (r + 1)) :
    layerCoord B r g (layerEquiv B r (layerOf B r a b h)) = (g : Mat) a b := by
  simp only [layerCoord, Equiv.symm_apply_apply]
  rfl

/-- The matrix with prescribed entries at block distance `r + 1` and zero entries elsewhere. -/
def layerMatrix (r : ℕ) : (Fin (layerDim B r) → E) →ₗ[E] Mat where
  toFun w := Matrix.of fun a b =>
    if h : (B.coordinateBlock b : ℕ) = B.coordinateBlock a + (r + 1) then
      w (layerEquiv B r (layerOf B r a b h)) else 0
  map_add' v w := by
    ext a b
    simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c w := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem layerMatrix_apply (r : ℕ) (w : Fin (layerDim B r) → E) (a b : Fin n) :
    layerMatrix B r w a b =
      if h : (B.coordinateBlock b : ℕ) = B.coordinateBlock a + (r + 1) then
        w (layerEquiv B r (layerOf B r a b h)) else 0 := rfl

theorem layerMatrix_distanceSupported (r : ℕ) (w : Fin (layerDim B r) → E) :
    DistanceSupported B r (layerMatrix B r w) := by
  intro a b hab
  rw [layerMatrix_apply, dite_eq_right (by omega)]

theorem det_one_add_layerMatrix (r : ℕ) (w : Fin (layerDim B r) → E) :
    (1 + layerMatrix B r w).det = 1 := by
  classical
  have hT : (1 + layerMatrix B r w).BlockTriangular B.coordinateBlock := by
    intro a b hab
    have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
    rw [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add, layerMatrix_apply,
      dite_eq_right (by rw [Fin.lt_def] at hab; omega)]
  rw [hT.det]
  apply Finset.prod_eq_one
  intro k _
  have hk : (1 + layerMatrix B r w).toSquareBlock B.coordinateBlock k = 1 := by
    ext i j
    have hij : B.coordinateBlock j.1 = B.coordinateBlock i.1 := j.2.trans i.2.symm
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.add_apply, layerMatrix_apply,
      dite_eq_right (by rw [hij]; omega), add_zero, Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.ext_iff]
  rw [hk, Matrix.det_one]

/-- The unipotent element `1 + layerMatrix B r w`, with inverse its adjugate. -/
def layerUnit (r : ℕ) (w : Fin (layerDim B r) → E) : G where
  val := 1 + layerMatrix B r w
  inv := (1 + layerMatrix B r w).adjugate
  val_inv := by rw [Matrix.mul_adjugate, det_one_add_layerMatrix, one_smul]
  inv_val := by rw [Matrix.adjugate_mul, det_one_add_layerMatrix, one_smul]

theorem layerUnit_mem (r : ℕ) (w : Fin (layerDim B r) → E) :
    layerUnit B r w ∈ distanceSubgroup B r := by
  have hval : ((layerUnit B r w : G) : Mat) - 1 = layerMatrix B r w := by
    change 1 + layerMatrix B r w - 1 = _
    rw [add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · rw [mem_unipotentSubgroup_iff_distanceSupported, hval]
    exact fun a b hab => layerMatrix_distanceSupported B r w a b (by omega)
  · rw [hval]
    exact layerMatrix_distanceSupported B r w

theorem layerCoord_layerUnit (r : ℕ) (w : Fin (layerDim B r) → E) :
    layerCoord B r (layerUnit B r w) = w := by
  funext j
  have hP := layer_blocks B ((layerEquiv B r).symm j)
  change (1 + layerMatrix B r w) _ _ = w j
  rw [Matrix.add_apply, Matrix.one_apply_ne (layer_ne B _), zero_add, layerMatrix_apply,
    dite_eq_left hP]
  congr 1
  rw [show layerOf B r _ _ hP = (layerEquiv B r).symm j from rfl, Equiv.apply_symm_apply]

theorem layerCoord_mul {r : ℕ} {g h : G} (hg : g ∈ distanceSubgroup B r)
    (hh : h ∈ distanceSubgroup B r) :
    layerCoord B r (g * h) = layerCoord B r g + layerCoord B r h := by
  funext j
  have hP := layer_blocks B ((layerEquiv B r).symm j)
  have hne := layer_ne B ((layerEquiv B r).symm j)
  have e : ((g * h : G) : Mat) =
      1 + ((g : Mat) - 1) + ((h : Mat) - 1) + ((g : Mat) - 1) * ((h : Mat) - 1) := by
    rw [Units.val_mul]
    noncomm_ring
  have h0 := hg.2.mul_apply_eq_zero hh.2 (a := ((layerEquiv B r).symm j).1.1.1)
    (c := ((layerEquiv B r).symm j).1.1.2) (by omega)
  simp only [layerCoord, Pi.add_apply]
  rw [e, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, h0, Matrix.sub_apply,
    Matrix.sub_apply, Matrix.one_apply_ne hne]
  ring

theorem layerCoord_eq_zero_iff {r : ℕ} {g : G} (hg : g ∈ distanceSubgroup B r) :
    layerCoord B r g = 0 ↔ g ∈ distanceSubgroup B (r + 1) := by
  constructor
  · intro h
    refine ⟨hg.1, fun a b hab => ?_⟩
    by_cases hab' : (B.coordinateBlock b : ℕ) ≤ B.coordinateBlock a + r
    · exact hg.2 a b hab'
    · have he : (B.coordinateBlock b : ℕ) = B.coordinateBlock a + (r + 1) := by omega
      have h1 := congrFun h (layerEquiv B r (layerOf B r a b he))
      rw [layerCoord_layerOf, Pi.zero_apply] at h1
      have hne : a ≠ b := by intro h'; subst h'; omega
      rw [Matrix.sub_apply, Matrix.one_apply_ne hne, h1, sub_zero]
  · intro h
    funext j
    have hP := layer_blocks B ((layerEquiv B r).symm j)
    have h1 := h.2 _ _ hP.le
    rw [Matrix.sub_apply, Matrix.one_apply_ne (layer_ne B _), sub_zero] at h1
    exact h1

/-! ### The linear displacement at a fixed block distance -/

/-- Conjugation by the inverse Levi point, in the coordinates at block distance `r + 1`. -/
def layerConj (x : B.Levi E) (r : ℕ) : Module.End E (Fin (layerDim B r) → E) where
  toFun w j := linearAdjoint (B.leviEmbedding E x⁻¹) (layerMatrix B r w)
    ((layerEquiv B r).symm j).1.1.1 ((layerEquiv B r).symm j).1.1.2
  map_add' v w := by
    funext j
    simp only [map_add, Matrix.add_apply, Pi.add_apply]
  map_smul' c w := by
    funext j
    simp only [map_smul, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

theorem layerConj_layerCoord (x : B.Levi E) (r : ℕ) (y : G) :
    layerConj B x r (layerCoord B r y) =
      layerCoord B r (B.leviEmbedding E x⁻¹ * y * (B.leviEmbedding E x⁻¹)⁻¹) := by
  funext j
  have hP := layer_blocks B ((layerEquiv B r).symm j)
  have hne := layer_ne B ((layerEquiv B r).symm j)
  have h1 : ((B.leviEmbedding E x⁻¹ : G) : Mat) * (((B.leviEmbedding E x⁻¹)⁻¹ : G) : Mat) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e : ((B.leviEmbedding E x⁻¹ * y * (B.leviEmbedding E x⁻¹)⁻¹ : G) : Mat) =
      1 + linearAdjoint (B.leviEmbedding E x⁻¹) ((y : Mat) - 1) := by
    rw [linearAdjoint_apply, Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, h1, add_sub_cancel]
  have hz : linearAdjoint (B.leviEmbedding E x⁻¹)
      (((y : Mat) - 1) - layerMatrix B r (layerCoord B r y))
      ((layerEquiv B r).symm j).1.1.1 ((layerEquiv B r).symm j).1.1.2 = 0 := by
    apply linearAdjoint_leviEmbedding_apply_eq_zero
    intro c d hc hd
    have hcd : (B.coordinateBlock d : ℕ) = B.coordinateBlock c + (r + 1) := by
      rw [hc, hd]
      exact hP
    have hne' : c ≠ d := by intro h'; subst h'; omega
    rw [Matrix.sub_apply, Matrix.sub_apply, layerMatrix_apply, dite_eq_left hcd, layerCoord_layerOf,
      Matrix.one_apply_ne hne', sub_zero, sub_self]
  rw [map_sub, Matrix.sub_apply, sub_eq_zero] at hz
  change linearAdjoint (B.leviEmbedding E x⁻¹) (layerMatrix B r (layerCoord B r y)) _ _ =
    ((B.leviEmbedding E x⁻¹ * y * (B.leviEmbedding E x⁻¹)⁻¹ : G) : Mat) _ _
  rw [← hz, e, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add]

/-! ### The determinant of the displacement -/

/-- The matrix with prescribed entries strictly above the diagonal blocks and zero entries
elsewhere. -/
def upperMatrix (w : UpperBlockPosition B → E) : Mat :=
  Matrix.of fun a b => if h : B.coordinateBlock a < B.coordinateBlock b then w ⟨(a, b), h⟩ else 0

theorem upperMatrix_single (q : UpperBlockPosition B) :
    upperMatrix B (Pi.single q (1 : E)) = Matrix.single q.1.1 q.1.2 (1 : E) := by
  ext a b
  simp only [upperMatrix, Matrix.of_apply, Matrix.single_apply]
  by_cases h : B.coordinateBlock a < B.coordinateBlock b
  · rw [dite_eq_left h, Pi.single_apply]
    by_cases hq : (⟨(a, b), h⟩ : UpperBlockPosition B) = q
    · subst hq
      simp
    · rw [ite_eq_right hq, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact hq rfl
  · rw [dite_eq_right h, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h q.property

/-- The strictly block lower matrices, in the coordinates `X ↦ (p ↦ X p.2 p.1)` indexed by the
transposed positions strictly above the diagonal blocks. -/
def lowerUpperEquiv :
    Submodule.restrictScalars E (lowerLie (E := E) B) ≃ₗ[E] (UpperBlockPosition B → E) where
  toFun X p := X.val p.1.2 p.1.1
  invFun w := ⟨(upperMatrix B w).transpose, by
    intro a b hab
    simp only [Matrix.transpose_apply, upperMatrix, Matrix.of_apply]
    rw [dite_eq_right (not_lt.mpr hab)]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := by
    apply Subtype.ext
    ext a b
    simp only [Matrix.transpose_apply, upperMatrix, Matrix.of_apply]
    by_cases h : B.coordinateBlock b < B.coordinateBlock a
    · rw [dite_eq_left h]
    · rw [dite_eq_right h, (mem_lowerLie B X.val).mp X.property a b (not_lt.mp h)]
  right_inv w := by
    funext p
    simp only [Matrix.transpose_apply, upperMatrix, Matrix.of_apply]
    rw [dite_eq_left p.property]

variable (x : B.Levi E)

/-- The operator `X ↦ X - Ad(x)⁻¹ X` of the strictly block upper matrices, in the coordinates
indexed by the positions strictly above the diagonal blocks. -/
def upperDisplacement : Module.End E (UpperBlockPosition B → E) :=
  (lowerUpperEquiv B).toLinearMap ∘ₗ twistedUpperRadicalOperator B (1 : E ≃ₐ[E] E) x ∘ₗ
    (lowerUpperEquiv B).symm.toLinearMap

theorem det_upperDisplacement :
    LinearMap.det (upperDisplacement B x) =
      LinearMap.det (twistedUpperRadicalOperator B (1 : E ≃ₐ[E] E) x) :=
  LinearMap.det_conj _ _

theorem upperDisplacement_apply (w : UpperBlockPosition B → E) (p : UpperBlockPosition B) :
    upperDisplacement B x w p =
      w p - linearAdjoint (B.leviEmbedding E x⁻¹) (upperMatrix B w) p.1.1 p.1.2 := by
  change (twistedOperator B (1 : E ≃ₐ[E] E) x (upperMatrix B w).transpose.transpose).transpose
    p.1.2 p.1.1 = _
  rw [Matrix.transpose_apply, Matrix.transpose_transpose, twistedOperator, LinearMap.sub_apply,
    Matrix.sub_apply, matrixSigma_apply, AlgEquiv.one_apply, LinearMap.restrictScalars_apply]
  congr 1
  simp only [upperMatrix, Matrix.of_apply]
  rw [dite_eq_left p.property]

theorem toMatrix'_upperDisplacement_apply (p q : UpperBlockPosition B) :
    LinearMap.toMatrix' (upperDisplacement B x) p q =
      (Pi.single q (1 : E) : UpperBlockPosition B → E) p -
        (B.leviEmbedding E x⁻¹).val p.1.1 q.1.1 *
          ((B.leviEmbedding E x⁻¹)⁻¹).val q.1.2 p.1.2 := by
  rw [LinearMap.toMatrix'_apply, upperDisplacement_apply, upperMatrix_single,
    linearAdjoint_single_apply]

/-- Conjugation by a Levi point preserves the block distance of matrix positions. -/
theorem toMatrix'_upperDisplacement_eq_zero {p q : UpperBlockPosition B}
    (h : blockDistance B p ≠ blockDistance B q) :
    LinearMap.toMatrix' (upperDisplacement B x) p q = 0 := by
  have hpq : p ≠ q := fun e => h (e ▸ rfl)
  rw [toMatrix'_upperDisplacement_apply, Pi.single_apply, ite_eq_right hpq, zero_sub, neg_eq_zero]
  by_cases h1 : B.coordinateBlock p.1.1 = B.coordinateBlock q.1.1
  · have h2 : B.coordinateBlock q.1.2 ≠ B.coordinateBlock p.1.2 := by
      intro h2
      apply h
      simp only [blockDistance]
      rw [h1, h2]
    rw [← map_inv, leviEmbedding_apply_eq_zero B x⁻¹⁻¹ h2, mul_zero]
  · rw [leviEmbedding_apply_eq_zero B x⁻¹ h1, zero_mul]

theorem blockTriangular_upperDisplacement :
    (LinearMap.toMatrix' (upperDisplacement B x)).BlockTriangular (blockDistance B) :=
  fun _ _ h => toMatrix'_upperDisplacement_eq_zero B x h.ne'

theorem layerMatrix_single (r : ℕ) (k : Fin (layerDim B r)) :
    layerMatrix B r (Pi.single k (1 : E)) =
      Matrix.single ((layerEquiv B r).symm k).1.1.1 ((layerEquiv B r).symm k).1.1.2 (1 : E) := by
  ext a b
  rw [layerMatrix_apply, Matrix.single_apply]
  by_cases h : (B.coordinateBlock b : ℕ) = B.coordinateBlock a + (r + 1)
  · rw [dite_eq_left h, Pi.single_apply]
    by_cases hk : layerEquiv B r (layerOf B r a b h) = k
    · rw [ite_eq_left hk, ite_eq_left]
      rw [← hk, Equiv.symm_apply_apply]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hk, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      apply hk
      rw [show layerOf B r _ _ h = (layerEquiv B r).symm k from rfl, Equiv.apply_symm_apply]
  · rw [dite_eq_right h, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h (layer_blocks B _)

/-- The linear displacement `w ↦ w - Ad(x)⁻¹ w` in the coordinates at block distance `r + 1`. -/
def layerDisplacement (r : ℕ) : Module.End E (Fin (layerDim B r) → E) :=
  LinearMap.id - layerConj B x r

theorem layerDisplacement_apply (r : ℕ) (w : Fin (layerDim B r) → E) :
    layerDisplacement B x r w = w - layerConj B x r w := rfl

theorem toMatrix'_layerDisplacement (r : ℕ) :
    LinearMap.toMatrix' (layerDisplacement B x r) =
      ((LinearMap.toMatrix' (upperDisplacement B x)).toSquareBlock (blockDistance B)
        (r + 1)).submatrix (layerEquiv B r).symm (layerEquiv B r).symm := by
  ext j k
  rw [Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply,
    toMatrix'_upperDisplacement_apply, LinearMap.toMatrix'_apply, layerDisplacement_apply,
    Pi.sub_apply]
  change _ - linearAdjoint (B.leviEmbedding E x⁻¹) (layerMatrix B r (Pi.single k 1)) _ _ = _
  rw [layerMatrix_single, linearAdjoint_single_apply]
  congr 1
  by_cases hjk : j = k
  · subst hjk
    simp
  · rw [Pi.single_apply, ite_eq_right hjk, Pi.single_apply, ite_eq_right]
    intro h
    exact hjk ((layerEquiv B r).symm.injective (Subtype.ext h))

theorem det_layerDisplacement (r : ℕ) :
    LinearMap.det (layerDisplacement B x r) =
      ((LinearMap.toMatrix' (upperDisplacement B x)).toSquareBlock (blockDistance B)
        (r + 1)).det := by
  rw [← LinearMap.det_toMatrix', toMatrix'_layerDisplacement, Matrix.det_submatrix_equiv_self]

/-- The determinants of the blocks of weights `1, …, N` multiply to the product over the
weights that occur, if every weight lies in `1, …, N`. -/
theorem prod_range_det_toSquareBlock {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (d : ι → ℕ) (J : Matrix ι ι K) {N : ℕ} (hd : ∀ i, 0 < d i)
    (hN : ∀ i, d i ≤ N) :
    ∏ r ∈ Finset.range N, (J.toSquareBlock d (r + 1)).det =
      ∏ s ∈ Finset.univ.image d, (J.toSquareBlock d s).det := by
  rw [← Finset.prod_image (s := Finset.range N) (g := fun r => r + 1)
    (f := fun s => (J.toSquareBlock d s).det) (fun a _ b _ h => Nat.succ_injective h)]
  symm
  apply Finset.prod_subset
  · intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    refine Finset.mem_image.2 ⟨d i - 1, Finset.mem_range.2 ?_, ?_⟩
    · have := hd i
      have := hN i
      omega
    · have := hd i
      omega
  · intro s _ hs
    have : IsEmpty {i // d i = s} :=
      ⟨fun i => hs (Finset.mem_image.2 ⟨i.1, Finset.mem_univ _, i.2⟩)⟩
    exact Matrix.det_isEmpty

/-- The layer determinants multiply to the determinant of `twistedUpperRadicalOperator B 1 x`. -/
theorem prod_det_layerDisplacement {M : ℕ} (hM : B.length ≤ M) :
    ∏ r ∈ Finset.range M, LinearMap.det (layerDisplacement B x r) =
      LinearMap.det (twistedUpperRadicalOperator B (1 : E ≃ₐ[E] E) x) := by
  simp_rw [det_layerDisplacement]
  rw [prod_range_det_toSquareBlock (blockDistance B) _ (fun p => ?_) (fun p => ?_),
    ← (blockTriangular_upperDisplacement B x).det, LinearMap.det_toMatrix', det_upperDisplacement]
  · have := p.2
    simp only [blockDistance]
    rw [Fin.lt_def] at this
    omega
  · have := (B.coordinateBlock p.1.2).isLt
    simp only [blockDistance]
    omega

theorem det_layerDisplacement_ne_zero
    (hx : LinearMap.det (twistedUpperRadicalOperator B (1 : E ≃ₐ[E] E) x) ≠ 0) (r : ℕ) :
    LinearMap.det (layerDisplacement B x r) ≠ 0 := by
  rw [← prod_det_layerDisplacement B x (M := r + 1 + B.length) (by omega)] at hx
  exact Finset.prod_ne_zero_iff.mp hx r (Finset.mem_range.mpr (by omega))

end Algebra

/-! ### Haar measure through the filtration -/

section Measure

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n)

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

local notation "Mat" => Matrix (Fin n) (Fin n) E
local notation "G" => GeneralLinear n E
local notation "U" => B.unipotentSubgroup E

omit [ValuativeRel E] [IsNonarchimedeanLocalField E] in
theorem continuous_layerCoord (r : ℕ) : Continuous (layerCoord (E := E) B r) :=
  continuous_pi fun _ => Units.continuous_val.matrix_elem _ _

theorem continuous_layerUnit (r : ℕ) : Continuous (layerUnit (E := E) B r) := by
  have h : Continuous fun w : Fin (layerDim B r) → E => (1 : Mat) + layerMatrix B r w :=
    continuous_const.add (LinearMap.continuous_on_pi _)
  exact Units.continuous_iff.mpr ⟨h, h.matrix_adjugate⟩

/-- Every point of the radical lies in a compact open subgroup. -/
theorem exists_compact_openSubgroup (y : U) :
    ∃ C : OpenSubgroup U, IsCompact (C : Set U) ∧ y ∈ C := by
  let e := B.unipotentAmbientEquivContinuous E
  obtain ⟨K, hK, hmem⟩ := Langlands.AllField.Parabolic.unipotentFiniteContainment E
    (LocalFieldData.ofInstances E) B {e.symm y}
  refine ⟨OpenSubgroup.comap (e.symm : U →* B.unipotentRadical E) e.symm.continuous K, ?_, ?_⟩
  · exact e.symm.toHomeomorph.isCompact_preimage.mpr hK
  · exact hmem _ (Finset.mem_singleton_self _)

variable (x : B.Levi E)

/-- The step factors multiply to the inverse absolute value of the determinant of
`twistedUpperRadicalOperator B 1 x`. -/
theorem displacementFiltrationFactor_eq
    (hT : LinearMap.det (twistedUpperRadicalOperator B (1 : E ≃ₐ[E] E) x) ≠ 0)
    (D : ∀ r, (Fin (layerDim B r) → E) ≃ₗ[E] (Fin (layerDim B r) → E))
    (hD : ∀ r, (LinearEquiv.det (D r) : E) = LinearMap.det (layerDisplacement B x r)) :
    HaarModulus.VectorFiltration.displacementFiltrationFactor D 0 B.length =
      (((residueAbsoluteNNReal E
        (LinearMap.det (twistedUpperRadicalOperator B (1 : E ≃ₐ[E] E) x)))⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hdist (r : ℕ) : (distribHaarChar E (LinearEquiv.det (D r)) : ℝ≥0) =
      residueAbsoluteNNReal E (LinearMap.det (layerDisplacement B x r)) := by
    apply NNReal.eq
    rw [HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue, hD r]
    rfl
  rw [← prod_det_layerDisplacement B x le_rfl, map_prod, ← Finset.prod_inv_distrib,
    ENNReal.ofNNReal_finsetProd, HaarModulus.VectorFiltration.displacementFiltrationFactor,
    ← Finset.range_eq_Ico]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [hdist r, ENNReal.coe_inv]
  exact (map_ne_zero _).mpr (det_layerDisplacement_ne_zero B x hT r)

/-- The pushforward of a Haar measure of a subgroup equal to `distanceSubgroup B 0` under
`u ↦ (x⁻¹ u x)⁻¹ u`, from the general filtration theorem. -/
theorem map_twistedConjugationMap_of_eq_distanceSubgroup
    (hT : LinearMap.det (twistedUpperRadicalOperator B (1 : E ≃ₐ[E] E) x) ≠ 0)
    (H : Subgroup G) (hH : distanceSubgroup B 0 = H) (hclosed : IsClosed (H : Set G))
    (hcover : ∀ y : H, ∃ C : OpenSubgroup H, IsCompact (C : Set H) ∧ y ∈ C)
    (hg : B.leviEmbedding E x⁻¹ ∈ Subgroup.normalizer (H : Set G))
    [mH : MeasurableSpace H] [hBH : BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] :
    μ.map (QuotientIntegration.twistedConjugationMap (HaarModulus.normalizerConj H ⟨_, hg⟩)) =
      ((residueAbsoluteNNReal E
        (LinearMap.det (twistedUpperRadicalOperator B (1 : E ≃ₐ[E] E) x)))⁻¹ : ℝ≥0) • μ := by
  subst hH
  obtain rfl : mH = borel _ := hBH.measurable_eq
  let D : ∀ r, (Fin (layerDim B r) → E) ≃ₗ[E] (Fin (layerDim B r) → E) := fun r =>
    LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr (det_layerDisplacement_ne_zero B x hT r))
  have hD (r : ℕ) : (LinearEquiv.det (D r) : E) = LinearMap.det (layerDisplacement B x r) := by
    rw [LinearEquiv.coe_det, LinearMap.coe_equivOfIsUnitDet]
  have key := HaarModulus.VectorFiltration.map_twistedConjugationMap_of_vectorFiltration
    (k := E) B.length (distanceSubgroup B) hclosed (distanceSubgroup_length B) hcover
    (fun r _ => distanceSubgroup_succ_le B r) (B.leviEmbedding E x⁻¹)
    (fun r _ => leviEmbedding_inv_mem_normalizer B x r) (layerDim B)
    (fun r y => layerCoord B r (y : G))
    (fun r _ y z => layerCoord_mul B y.2 z.2)
    (fun r _ y => layerCoord_eq_zero_iff B y.2)
    (fun r _ => (continuous_layerCoord B r).comp continuous_subtype_val)
    (fun r _ => GroupScheme.Dynamic.GradedCoordinates.isOpenMap_of_continuous_section
      (H := distanceSubgroup B r) (fun y => layerCoord B r (y : G))
      (fun y z => layerCoord_mul B y.2 z.2)
      (fun w => (⟨layerUnit B r w, layerUnit_mem B r w⟩ : distanceSubgroup B r))
      ((continuous_layerUnit B r).subtype_mk _) (fun w => layerCoord_layerUnit B r w))
    (fun r _ w => ⟨⟨layerUnit B r w, layerUnit_mem B r w⟩, layerCoord_layerUnit B r w⟩)
    D
    (fun r _ y => by
      rw [LinearMap.equivOfIsUnitDet_apply]
      exact congrArg (layerCoord B r (y : G) - ·) (layerConj_layerCoord B x r y))
    μ
  rw [ENNReal.smul_def, ← displacementFiltrationFactor_eq B x hT D hD]
  exact key

end Measure

end RadicalDistance

open RadicalDistance in
/-- **Haar measure under the commutator map of a block unipotent radical** (proof of
`RadicalConjugationPushforwardStatement`, every block shape). -/
theorem radicalConjugationPushforward : RadicalConjugationPushforwardStatement.{v} := by
  intro E _ _ _ _ n B _ _ μ _ x hx
  have hD : twistedRelativeParabolicDiscriminant B (1 : E ≃ₐ[E] E) x ≠ 0 := by
    rwa [twistedRelativeParabolicDiscriminant_one]
  have hT : LinearMap.det (twistedUpperRadicalOperator B (1 : E ≃ₐ[E] E) x) ≠ 0 := by
    intro h
    apply hD
    rw [twistedRelativeParabolicDiscriminant_eq_det_lower_mul_det_upper, h, mul_zero]
  have hgU : B.leviEmbedding E x⁻¹ ∈
      Subgroup.normalizer (B.unipotentSubgroup E : Set (GeneralLinear n E)) :=
    distanceSubgroup_zero (E := E) B ▸ leviEmbedding_inv_mem_normalizer B x 0
  have hfun : twistedRadicalFibre (1 : E ≃ₐ[E] E) B x =
      QuotientIntegration.twistedConjugationMap
        (HaarModulus.normalizerConj (B.unipotentSubgroup E) ⟨_, hgU⟩) := by
    funext y
    apply Subtype.ext
    rw [coe_twistedRadicalFibre_one]
    simp only [QuotientIntegration.twistedConjugationMap, Subgroup.coe_mul, Subgroup.coe_inv,
      HaarModulus.normalizerConj_apply, map_inv]
    group
  rw [← twistedRelativeParabolicDiscriminant_one,
    ← inv_absolute_det_twistedUpperRadicalOperator (1 : E ≃ₐ[E] E) B isCyclicAlgebra_one x hD,
    hfun]
  exact map_twistedConjugationMap_of_eq_distanceSubgroup B x hT _ (distanceSubgroup_zero B)
    (B.isClosed_unipotentSubgroup E) (exists_compact_openSubgroup B) hgU μ

end Langlands.BaseChange
