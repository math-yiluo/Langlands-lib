import Langlands.BaseChange.CyclicJacquetBalancedTable
import Langlands.BaseChange.CyclicJacquetSteinbergCellModel
import Langlands.BaseChange.CyclicSteinbergRotationTrace
import Langlands.Representation.Classification.CuspidalProductContragredient
import Langlands.Representation.Tensor.ProductFiltration

/-!
# Induced blocks of the equal-row Jacquet table

Each target block carries a cyclic Steinberg product shifted by the determinant
power of its position in a source row.
-/

open scoped BigOperators

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric MinimalRepresentativeTables CyclicPrincipalSeriesRowFactorization
open CyclicSteinbergRotationTrace Langlands.Parabolic Unramified

universe u v

variable {N r : ℕ} {C : BlockShape N} (hdiv : ∀ i, r ∣ C.size i)

include hdiv in
theorem balancedTargetRank_eq (i : Fin C.length) : C.size i = r * (C.size i / r) := by
  rw [Nat.mul_comm]
  exact (Nat.div_mul_cancel (hdiv i)).symm

include hdiv in
theorem balancedTargetRank_pos (i : Fin C.length) : 0 < C.size i / r := by
  by_contra! h
  have hzero : C.size i / r = 0 := Nat.eq_zero_of_le_zero h
  have hrank := balancedTargetRank_eq hdiv i
  rw [hzero, Nat.mul_zero] at hrank
  exact Nat.ne_of_gt (C.positive i) hrank

/-- The `r` equal parts of a target block in the equal-row table. -/
def balancedTargetShape (i : Fin C.length) : BlockShape (C.size i) :=
  (BlockShape.uniform r (C.size i / r) (balancedTargetRank_pos hdiv i)).rankCast
    (balancedTargetRank_eq hdiv i).symm

/-- The number of positions before this cut, the same in every source row. -/
def balancedTargetPrefix (r : ℕ) (i : Fin C.length) : ℕ :=
  ∑ l with l < i, C.size l / r

/-- The real shift of the cyclic product in target block `i`. -/
def balancedTargetExponent (n r : ℕ) (i : Fin C.length) : ℝ :=
  cyclicSteinbergCutExponent n (balancedTargetPrefix r i) (C.size i / r)

private theorem genShapeIndex_symm_val {n t : ℕ} {a : Fin t → ℕ} {ha : ∑ j, a j = n}
    (hlen : (genShape a ha).length = t) (j : Fin t) (hj : 0 < a j) :
    ((genShapeIndex a ha).symm ⟨j, hj⟩).val = j.val := by
  let e := genShapeIndex a ha
  let f : Fin t → Fin t := fun k => (e ((finCongr hlen).symm k)).val
  have hf : StrictMono f := (genShapeIndex_strictMono (v := a) (hv := ha)).comp
    (fun _ _ h => h)
  let k := e.symm ⟨j, hj⟩
  have he : f (finCongr hlen k) = j := by
    dsimp only [f, k]
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact congrArg Fin.val (hf.apply_eq.symm.trans he)

private theorem genShape_eq_of_sizes {n : ℕ} (D : BlockShape n) {a : Fin D.length → ℕ}
    (ha : ∑ j, a j = n) (h : a = D.size) : genShape a ha = D := by
  subst a
  exact genShape_size D

section EqualRows

variable {m d : ℕ} (h : m + 1 = r * (d + 1))
  {C : BlockShape (m + 1)} (hdiv : ∀ i, r ∣ C.size i)
  {w : MinimalRepresentatives (rowShape h) C}
  (hw : tablesEquiv (rowShape h) C w = cyclicJacquetBalancedTable h C hdiv)

include hw

private theorem balancedEntry (i : Fin C.length) (j : Fin r) :
    (tablesEquiv (rowShape h) C w).1 i j = C.size i / r :=
  congrArg (fun a => a.1 i j) hw

/-- A balanced target refinement is already in source row order. -/
theorem balancedTable_target (i : Fin C.length) : target w i = balancedTargetShape hdiv i := by
  let D := balancedTargetShape hdiv i
  have hx : (tablesEquiv (rowShape h) C w).1 i = D.size := funext (balancedEntry h hdiv hw i)
  exact genShape_eq_of_sizes D _ hx

set_option maxHeartbeats 1500000 in
theorem balancedTable_targetIndex_val (i : Fin C.length) (j : Fin r)
    (hpos : 0 < (tablesEquiv (rowShape h) C w).1 i j) :
    (tableTargetIndex w i j hpos).val = j.val := by
  have hlen : (target w i).length = r :=
    congrArg (fun D : BlockShape (C.size i) => D.length) (balancedTable_target h hdiv hw i)
  unfold tableTargetIndex
  unfold target at hlen
  exact genShapeIndex_symm_val hlen j hpos

end EqualRows

attribute [local instance] heckeFieldTopology

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false in
local notation "SmoothAt" k =>
  SmoothRep.{0, u, max u v} ℂ (GeneralLinear k F.Carrier)

/-- The cyclic Steinberg product in a target block with the common cut shift. -/
def balancedTargetBlock (n : ℕ) (hr : 0 < r) (ζ : ℂˣ) (i : Fin C.length) :=
  twist ((T).determinantPowerCharacter (C.size i) (balancedTargetExponent n r i))
    (centeredSteinbergProduct.{u, v} F (balancedTargetRank_eq hdiv i)
      (balancedTargetRank_pos hdiv i) hr ζ)

private def cutProduct {k : ℕ} (D : BlockShape k) (n b : ℕ) (ζ : ℂˣ) :=
  (T).normalizedProductInduced D (fun j =>
    (phasedSteinbergCut.{u, v} F n b (D.size j) (D.positive j) (ζ ^ j.val)).representation)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1500000 in
private theorem cutProduct_uniform {k N : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hN : N = r * k) (n b : ℕ) (ζ : ℂˣ) :
    let D := (BlockShape.uniform r k hk).rankCast hN.symm
    let s := cyclicSteinbergCutExponent n b k
    Nonempty ((cutProduct.{u, v} F D n b ζ).Equiv
      (twist ((T).determinantPowerCharacter N s)
        (centeredSteinbergProduct.{u, v} F hN hk hr ζ))) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hNpos : 0 < N := hN.symm ▸ Nat.mul_pos hr hk
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hNpos)
  dsimp only
  let D := rowShape hN
  let s := cyclicSteinbergCutExponent n b (a + 1)
  let σ (j : Fin D.length) := twist ((T).determinantUnramifiedCharacter (a + 1) (ζ ^ j.val))
    (CyclicCenteredSteinberg.steinberg.{u, v} F a).representation
  obtain ⟨E⟩ := @Classification.CuspidalProductContragredient.nonempty_twist_productEquiv
    p _ F T _ D s _ _ _ σ
  refine ⟨((T).normalizedProductInducedEquiv D (fun j => ?_)).trans E.symm⟩
  apply equivOfRepresentationEq
  change twist ((T).determinantUnramifiedCharacter (a + 1) (ζ ^ j.val))
      (twist ((T).determinantPowerCharacter (a + 1) s)
        (CyclicCenteredSteinberg.steinberg.{u, v} F a).representation) =
    twist ((T).determinantPowerCharacter (a + 1) s) (σ j)
  unfold σ
  rw [twist_twist, twist_twist]
  exact congrArg (fun χ => twist χ (CyclicCenteredSteinberg.steinberg.{u, v} F a).representation)
    (mul_comm ((T).determinantUnramifiedCharacter (a + 1) (ζ ^ j.val))
      ((T).determinantPowerCharacter (a + 1) s))

private theorem eq_of_cast_cut (n b : ℕ) {k k' : ℕ} (hs : k = k')
    (hk : 0 < k) (hk' : 0 < k') (z : ℂˣ) (A : SmoothAt k)
    (hA : cast (congrArg (fun k => SmoothAt k) hs) A =
      phasedSteinbergCut.{u, v} F n b k' hk' z) :
    A = phasedSteinbergCut.{u, v} F n b k hk z := by
  subst k'
  exact hA

variable {m d : ℕ} (h : m + 1 = r * (d + 1)) (ζ : ℂˣ)
  {C : BlockShape (m + 1)} (hdiv : ∀ i, r ∣ C.size i)
  {w : MinimalRepresentatives (rowShape h) C}
  (hw : tablesEquiv (rowShape h) C w = cyclicJacquetBalancedTable h C hdiv)

attribute [local irreducible] source target

include hw in
set_option maxHeartbeats 2000000 in
private theorem targetFactor_balanced (i : Fin C.length) (q : Fin (target w i).length) :
    targetCellFactor w F T (flattenedSourceFactor F T w (steinbergSourceCells.{u, v} F h ζ w)) i q =
      phasedSteinbergCut.{u, v} F (d + 1) (balancedTargetPrefix r i)
        ((target w i).size q) ((target w i).positive q) (ζ ^ q.val) := by
  let e : Fin (target w i).length ≃
      {j : Fin r // 0 < (tablesEquiv (rowShape h) C w).1 i j} :=
    by unfold target; exact genShapeIndex _ _
  obtain ⟨⟨j, hj⟩, rfl⟩ := e.symm.surjective q
  change targetCellFactor w F T
      (flattenedSourceFactor F T w (steinbergSourceCells.{u, v} F h ζ w)) i
        (tableTargetIndex w i j hj) = _
  have hprefix : (∑ l with l < i, (tablesEquiv (rowShape h) C w).1 l j) =
      balancedTargetPrefix r i := Finset.sum_congr rfl fun l _ => balancedEntry h hdiv hw l j
  have hcell := cyclicJacquetSteinbergCellModel.{u, v} F h ζ w i j hj
  unfold CyclicJacquetSteinbergCellModelStatement at hcell
  dsimp only at hcell
  have hval : (e.symm ⟨j, hj⟩).val = j.val := balancedTable_targetIndex_val h hdiv hw i j hj
  rw [hval]
  apply eq_of_cast_cut F _ _ (tableTargetIndex_size w i j hj) _ hj
  simpa only [hprefix] using hcell

private def cutProduct_shapeEquiv {k : ℕ} {D E : BlockShape k} (hDE : D = E)
    (n b : ℕ) (ζ : ℂˣ) : (cutProduct.{u, v} F D n b ζ).Equiv
      (cutProduct.{u, v} F E n b ζ) := by
  subst E
  exact Representation.Equiv.refl _

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2500000 in
include hw in
private theorem targetBlock_balancedEquiv (hr : 0 < r) (i : Fin C.length) :
    Nonempty ((RefinedInductionTensor.blockRepresentations F T C (target w)
      (targetTableFactors F T w (steinbergSourceCells.{u, v} F h ζ w)) i).Equiv
      (balancedTargetBlock.{u, v} hdiv F (d + 1) hr ζ i)) := by
  let D := target w i
  let b := balancedTargetPrefix r i
  let data (j : Fin D.length) := targetCellFactor w F T
    (flattenedSourceFactor F T w (steinbergSourceCells.{u, v} F h ζ w)) i j
  change Nonempty (((T).normalizedProductInduced D (fun j => (data j).representation)).Equiv _)
  have E : ((T).normalizedProductInduced D (fun j => (data j).representation)).Equiv
      (cutProduct.{u, v} F D (d + 1) b ζ) :=
    (T).normalizedProductInducedEquiv D (fun j =>
      SmoothRep.equivOfIso (CategoryTheory.eqToIso (targetFactor_balanced F h ζ hdiv hw i j)))
  exact ⟨E.trans ((cutProduct_shapeEquiv F (balancedTable_target h hdiv hw i) (d + 1) b ζ).trans
    (cutProduct_uniform F (balancedTargetRank_pos hdiv i) hr (balancedTargetRank_eq hdiv i)
      (d + 1) b ζ).some)⟩

/-- The representation on the equal-row Jacquet table is the external tensor
of shifted cyclic Steinberg products of the target block ranks. -/
def CyclicJacquetBalancedBlocksStatement : Prop :=
  tablesEquiv (rowShape h) C w = cyclicJacquetBalancedTable h C hdiv →
  ∀ (hr : 0 < r), Nonempty ((steinbergTableRepresentation.{u, v} F h ζ w).Equiv
    (FiniteTensor.external (balancedTargetBlock.{u, v} hdiv F (d + 1) hr ζ)))

set_option maxHeartbeats 2500000 in
theorem cyclicJacquetBalancedBlocks :
    CyclicJacquetBalancedBlocksStatement.{u, v} F h ζ hdiv (w := w) := by
  intro htable hr
  exact ⟨FiniteTensorFiltration.externalCongr
    (fun i => (targetBlock_balancedEquiv F h ζ hdiv htable hr i).some)⟩

end Langlands.BaseChange.CyclicJacquetTableRefinement
