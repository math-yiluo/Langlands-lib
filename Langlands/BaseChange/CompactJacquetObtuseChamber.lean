import Langlands.BaseChange.CompactJacquetChamberRegularity
import Langlands.BaseChange.CompactJacquetFlattenedChamberCutoff
import Langlands.BaseChange.CompactJacquetObtuseRefinement
import Langlands.Group.GL.ReindexCongr

/-! # The cut tests for the obtuse cutoff of the regular slope chamber -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Geometric JacquetLanglands

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

local notation "C" => B.flatten S
local notation "e" => B.flattenBlockEquiv S
local notation "x" => fun m => compactJacquetCenteredSlope C (compactJacquetBlockOrders C m)

private theorem strictAnti_of_adjacent {r : ℕ} {a : Fin r → ℚ}
    (h : ∀ j k, j.val + 1 = k.val → a k < a j) : StrictAnti a := by
  cases r with
  | zero => intro j; exact j.elim0
  | succ r =>
    let a' : Fin (r + 1) → ℚᵒᵈ := a
    exact (Fin.strictMono_iff_lt_succ (f := a')).mpr (fun j => h j.castSucc j.succ rfl)

private theorem removedCutTests (a : Fin (C).length → ℚ) :
    (∀ i : Fin B.length, StrictAnti (fun j => a (e ⟨i, j⟩))) ↔
      ∀ k : Fin ((C).length - 1), (C).cutCoordinate k ∉ B.cuts →
        a ((C).cutRightBlock k) < a ((C).cutLeftBlock k) := by
  constructor
  · intro h k hk
    let l := (C).cutLeftBlock k
    let r := (C).cutRightBlock k
    have hlr : l < r := by change k.val < k.val + 1; omega
    have hcoarse : ((e).symm l).1 = ((e).symm r).1 := by
      by_contra hne
      exact hk ((B.flatten_cutCoordinate_mem_iff S k).2 hne)
    have hinner : ((e).symm l).2.val < ((e).symm r).2.val := by
      have hlr' : e ((e).symm l) < e ((e).symm r) := by simpa only [Equiv.apply_symm_apply] using hlr
      rcases (B.flattenBlockEquiv_lt_iff S _ _).mp hlr' with hlt | ⟨_, hlt⟩
      · exact False.elim (hlt.ne hcoarse)
      · exact hlt
    generalize hj : (e).symm l = q at hcoarse hinner
    generalize hj' : (e).symm r = q' at hcoarse hinner
    obtain ⟨i, j⟩ := q
    obtain ⟨i', j'⟩ := q'
    change i = i' at hcoarse
    subst i'
    have hl : e ⟨i, j⟩ = l := by rw [← hj, Equiv.apply_symm_apply]
    have hr : e ⟨i, j'⟩ = r := by rw [← hj', Equiv.apply_symm_apply]
    change a r < a l
    rw [← hl, ← hr]
    exact h i hinner
  · intro h i
    apply strictAnti_of_adjacent
    intro j j' hadj
    have hval (t : Fin (S i).length) :
        (e ⟨i, t⟩).val = (∑ p : Fin i.val, (S (Fin.castLE i.isLt.le p)).length) + t.val :=
      finSigmaFinEquiv_apply (n := fun b => (S b).length) ⟨i, t⟩
    have hnext : (e ⟨i, j⟩).val + 1 = (e ⟨i, j'⟩).val := by
      rw [hval j, hval j', Nat.add_assoc, hadj]
    let k : Fin ((C).length - 1) := ⟨(e ⟨i, j⟩).val, by have := (e ⟨i, j'⟩).isLt; omega⟩
    have hl : (C).cutLeftBlock k = e ⟨i, j⟩ := Fin.ext rfl
    have hr : (C).cutRightBlock k = e ⟨i, j'⟩ := Fin.ext hnext
    have hk : (C).cutCoordinate k ∉ B.cuts := by
      rw [B.flatten_cutCoordinate_mem_iff S k, hl, hr]
      simp
    simpa only [hl, hr] using h k hk

private theorem reindex_blockData {a b : ℕ} (h : a = b) (g : GeneralLinear a F) :
    ((reindex (finCongr h) g ∈ compactJacquetSingleSlopeSet b) ↔
      g ∈ compactJacquetSingleSlopeSet a) ∧
    (IsRegularSemisimple (reindex (finCongr h) g) ↔ IsRegularSemisimple g) ∧
    ((LocalFieldData.ofInstances F).ord (determinant (reindex (finCongr h) g) : Fˣ) : ℚ) / b =
      ((LocalFieldData.ofInstances F).ord (determinant g : Fˣ) : ℚ) / a := by
  subst b
  rw [RankinSelberg.reindex_finCongr_self]
  simp

private theorem fine_blockData (m : (C).Levi F) (i : Fin B.length) (j : Fin (S i).length) :
    let z := flattenedLeviProductEquiv F B S m
    let k := e ⟨i, j⟩
    ((z i j ∈ compactJacquetSingleSlopeSet ((S i).size j)) ↔
      m k ∈ compactJacquetSingleSlopeSet ((C).size k)) ∧
    (IsRegularSemisimple (z i j) ↔ IsRegularSemisimple (m k)) ∧
    (compactJacquetBlockOrders (S i) (z i) j : ℚ) / (S i).size j =
      (compactJacquetBlockOrders C m k : ℚ) / (C).size k := by
  dsimp only [compactJacquetBlockOrders]
  rw [flattenedLeviProductEquiv_apply]
  exact reindex_blockData (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩) _

private theorem regularLeviChamber_iff {r : ℕ} (D : BlockShape r) (m : D.Levi F) :
    m ∈ compactJacquetRegularLeviChamber D ↔
      (∀ j, m j ∈ compactJacquetSingleSlopeSet (D.size j) ∧ IsRegularSemisimple (m j)) ∧
      StrictAnti (compactJacquetCenteredSlope D (compactJacquetBlockOrders D m)) := by
  change (m ∈ compactJacquetSlopeChamber D ∧ IsRegularSemisimple (D.leviEmbedding F m)) ↔ _
  constructor
  · rintro ⟨hs, hr⟩
    obtain ⟨hSlope, hOrder⟩ := mem_compactJacquetSlopeChamber_iff_orders D m |>.mp hs
    exact ⟨fun j => ⟨hSlope j, (compactJacquetChamberRegularity D m hs).1 hr j⟩, hOrder⟩
  · rintro ⟨hb, hOrder⟩
    have hs := (mem_compactJacquetSlopeChamber_iff_orders D m).2 ⟨fun j => (hb j).1, hOrder⟩
    exact ⟨hs, (compactJacquetChamberRegularity D m hs).2 (fun j => (hb j).2)⟩

private theorem flattenedChamber_iff (m : (C).Levi F) :
    m ∈ compactJacquetFlattenedChamber B S ↔
      (∀ k, m k ∈ compactJacquetSingleSlopeSet ((C).size k) ∧ IsRegularSemisimple (m k)) ∧
      (∀ k : Fin ((C).length - 1), (C).cutCoordinate k ∉ B.cuts →
        x m ((C).cutRightBlock k) < x m ((C).cutLeftBlock k)) := by
  let z := flattenedLeviProductEquiv F B S m
  change (∀ i ∈ (Set.univ : Set (Fin B.length)), z i ∈ compactJacquetRegularLeviChamber (S i)) ↔ _
  simp only [Set.mem_univ, forall_const, regularLeviChamber_iff, ← removedCutTests B S]
  have hs (i : Fin B.length) (j j' : Fin (S i).length) :
      compactJacquetCenteredSlope (S i) (compactJacquetBlockOrders (S i) (z i)) j' <
        compactJacquetCenteredSlope (S i) (compactJacquetBlockOrders (S i) (z i)) j ↔
        x m (e ⟨i, j'⟩) < x m (e ⟨i, j⟩) := by
    simp only [compactJacquetCenteredSlope, sub_lt_sub_iff_right]
    rw [(fine_blockData B S m i j).2.2, (fine_blockData B S m i j').2.2]
  constructor
  · intro h
    refine ⟨?_, fun i j j' hj => (hs i j j').mp ((h i).2 hj)⟩
    intro k
    obtain ⟨⟨i, j⟩, rfl⟩ := (e).surjective k
    exact ⟨(fine_blockData B S m i j).1.mp ((h i).1 j).1,
      (fine_blockData B S m i j).2.1.mp ((h i).1 j).2⟩
  · rintro ⟨hb, ho⟩ i
    refine ⟨fun j => ?_, fun j j' hj => (hs i j j').mpr (ho i hj)⟩
    exact ⟨(fine_blockData B S m i j).1.mpr (hb (e ⟨i, j⟩)).1,
      (fine_blockData B S m i j).2.1.mpr (hb (e ⟨i, j⟩)).2⟩

/-- The obtuse cutoff leaves the ordinary adjacent-slope tests at removed cuts
and imposes the centered prefix tests at retained cuts. -/
def CompactJacquetObtuseChamberStatement : Prop :=
  ∀ m : (C).Levi F, m ∈ compactJacquetCutoffChamber B S (compactJacquetObtuseSet B) ↔
    (∀ k, m k ∈ compactJacquetSingleSlopeSet ((C).size k) ∧ IsRegularSemisimple (m k)) ∧
    (∀ k : Fin ((C).length - 1), (C).cutCoordinate k ∉ B.cuts →
      x m ((C).cutRightBlock k) < x m ((C).cutLeftBlock k)) ∧
    (∀ k : Fin ((C).length - 1), (C).cutCoordinate k ∈ B.cuts →
      0 < slopePartialSum (fun l => ((C).size l : ℚ) * x m l) (k.val + 1))

theorem compactJacquetObtuseChamber : CompactJacquetObtuseChamberStatement (F := F) B S := by
  intro m
  change ((flattenedLeviEquivContinuous F B S m).val ∈ compactJacquetObtuseSet B ∧
    m ∈ compactJacquetFlattenedChamber B S) ↔ _
  rw [compactJacquetObtuseRefinement B S m, flattenedChamber_iff B S m]
  exact ⟨fun ⟨hp, hb, ho⟩ => ⟨hb, ho, hp⟩, fun ⟨hb, ho, hp⟩ => ⟨hp, hb, ho⟩⟩

end Langlands.BaseChange
