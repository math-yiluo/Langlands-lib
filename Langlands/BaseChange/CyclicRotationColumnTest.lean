import Langlands.BaseChange.RotationCosetTables
import Langlands.BaseChange.CyclicSteinbergRectangularParameters
import Langlands.Representation.Hecke.TestFunction

/-! # Column invariance of the rotation-coset tests -/

noncomputable section

namespace Langlands.BaseChange.CyclicRotationColumnTest

open GeneralLinear Geometric ValuativeRel Hecke
open CyclicSteinbergRectangularParameters RotationCosetTables
open BushnellKutzko BushnellKutzko.SplitTypeJacquet

universe u

private theorem startN_dvd {n r : ℕ} (C : BlockShape n) (hC : ∀ i, r ∣ C.size i) (j : ℕ) :
    r ∣ C.startN j := by
  unfold BlockShape.startN
  exact Finset.dvd_sum (fun i _ => hC i)

private theorem div_lt_of_blockIndex_lt {n r : ℕ} (C : BlockShape n) (hr : 0 < r)
    (hC : ∀ i, r ∣ C.size i) {i j : Fin n} (hij : blockIndex C i < blockIndex C j) :
    i.val / r < j.val / r := by
  let k := blockIndex C j
  have hi : i.val < C.startN k := (C.lt_startN_iff i k).mpr hij
  have hj : C.startN k ≤ j.val := (C.blockIndex_spec j).1
  obtain ⟨a, ha⟩ := startN_dvd C hC k
  have hi' : i.val / r < a := (Nat.div_lt_iff_lt_mul hr).mpr (by simpa only [ha, Nat.mul_comm] using hi)
  have hj' : a ≤ j.val / r := (Nat.le_div_iff_mul_le hr).mpr (by simpa only [ha, Nat.mul_comm] using hj)
  exact hi'.trans_le hj'

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m r d s e : ℕ} {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

set_option hygiene false in
local notation "G" => GeneralLinear (m + 1) F

/-- The uniform column parahoric lies in every parahoric whose consecutive
block sizes are multiples of the column size. -/
theorem columnParahoric_le (h : m + 1 = r * d) (hr : 0 < r) (C : BlockShape (m + 1))
    (hC : ∀ i, r ∣ C.size i) :
    (rotationParahoric hϖ (columnShape h hr)).toSubgroup ≤ (rotationParahoric hϖ C).toSubgroup := by
  have hblk (i : Fin (m + 1)) : blkOf (columnShape h hr) i = i.val / r :=
    (blkOf_columnShape h hr i).trans (columnNumber_eq_div (finCongr h i))
  have hentry {x : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
      (hx : InOrd (blkOf (columnShape h hr)) x) : InOrd (blkOf C) x := by
    intro i j
    refine ⟨(hx i j).1, fun hij => (hx i j).2 ?_⟩
    rw [hblk, hblk]
    exact div_lt_of_blockIndex_lt C hr hC hij
  intro g hg
  exact ⟨hentry hg.1, hentry hg.2⟩

private theorem repeatShape_rotation_zpow_mem_normalizer (α : BlockShape s)
    (hN : e * s = m + 1) (k : ℤ) :
    blockRotation hϖ (m + 1) ^ (k * (s : ℤ)) ∈
      Subgroup.normalizer (J0 F (blkOf (repeatShape α e (m + 1) hN)) : Set G) := by
  let K := J0 F (blkOf (repeatShape α e (m + 1) hN))
  have h : iwahoriRotation hϖ m ^ s ∈ Subgroup.normalizer (K : Set G) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro g
    exact (iwahoriRotation_pow_conj_mem_J0_repeatShape_iff hϖ α e hN g).symm
  rw [mul_comm, zpow_mul, zpow_natCast, blockRotation_succ]
  exact (Subgroup.normalizer (K : Set G)).zpow_mem h k

/-- The rotation-coset test of a repeated shape with all block sizes divisible
by `r` is bi-invariant by the uniform column parahoric of block size `r`. -/
theorem rotationCosetTest_mem_biInvariant_column (h : m + 1 = r * d) (hr : 0 < r)
    (α : BlockShape s) (hα : ∀ i, r ∣ α.size i) (hN : e * s = m + 1) (k : ℤ) :
    rotationCosetTest hϖ (repeatShape α e (m + 1) hN) (k * (s : ℤ)) ∈
      TestFunction.biInvariant (rotationParahoric hϖ (columnShape h hr)).toSubgroup
        (rotationParahoric hϖ (columnShape h hr)).toSubgroup := by
  classical
  let C := repeatShape α e (m + 1) hN
  let K := (rotationParahoric hϖ (columnShape h hr)).toSubgroup
  let P := J0 F (blkOf C)
  let a := blockRotation hϖ (m + 1) ^ (k * (s : ℤ))
  have hKP : K ≤ P := columnParahoric_le hϖ h hr C (fun i => hα _)
  have hn := repeatShape_rotation_zpow_mem_normalizer hϖ α hN k
  change (rotationCosetTest hϖ C (k * (s : ℤ))) ∈ TestFunction.biInvariant K K
  constructor
  · intro l x
    have hl := (Subgroup.mem_normalizer_iff.mp
      ((Subgroup.normalizer (P : Set G)).inv_mem hn) (l : G)).mp (hKP l.property)
    have he : a⁻¹ * ((l : G) * x) = (a⁻¹ * (l : G) * a) * (a⁻¹ * x) := by group
    rw [rotationCosetTest_apply, rotationCosetTest_apply]
    change (if a⁻¹ * ((l : G) * x) ∈ P then _ else _) = (if a⁻¹ * x ∈ P then _ else _)
    rw [he, P.mul_mem_cancel_left (by simpa only [inv_inv] using hl)]
  · intro l x
    rw [rotationCosetTest_apply, rotationCosetTest_apply]
    change (if a⁻¹ * (x * (l : G)) ∈ P then _ else _) = (if a⁻¹ * x ∈ P then _ else _)
    rw [← mul_assoc, P.mul_mem_cancel_right (hKP l.property)]

end Langlands.BaseChange.CyclicRotationColumnTest

namespace Langlands.BaseChange

open GeneralLinear ValuativeRel Hecke RotationCosetTables CyclicSteinbergRectangularParameters

universe u

/-- Repeated-shape rotation tests with all block sizes divisible by `r` are
bi-invariant under the uniform column parahoric of block size `r`. -/
def CyclicRotationColumnTestStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {m r d s e : ℕ} {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)
    (h : m + 1 = r * d) (hr : 0 < r) (α : BlockShape s)
    (_hα : ∀ i, r ∣ α.size i) (hN : e * s = m + 1) (k : ℤ),
    rotationCosetTest hϖ (repeatShape α e (m + 1) hN) (k * (s : ℤ)) ∈
      TestFunction.biInvariant (rotationParahoric hϖ (columnShape h hr)).toSubgroup
        (rotationParahoric hϖ (columnShape h hr)).toSubgroup

theorem cyclicRotationColumnTest : CyclicRotationColumnTestStatement.{u} := by
  intro F hF hV hT hL m r d s e ϖ hϖ h hr α hα hN k
  exact CyclicRotationColumnTest.rotationCosetTest_mem_biInvariant_column hϖ h hr α hα hN k

end Langlands.BaseChange
