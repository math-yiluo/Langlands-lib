import Langlands.Endoscopy.Classical.UnitaryRationalChart
import Langlands.Endoscopy.Classical.UnitaryLevi
import Langlands.Endoscopy.Classical.SplitBCSingleCut
import Langlands.Endoscopy.Classical.TitsUnitaryProof

/-! # Maximal parabolics in the signed unitary families -/

noncomputable section
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Langlands.PadicField.CanonicalLocalField

namespace Langlands.Endoscopy.QuasiSplitUnitary
open GroupScheme CoTempered EvenOrthogonal.Cuts SplitBC.LeviBlocks SelfDualBlocks
open SplitBC (Family Index size cutLabel cutLabel_monotone cutLabel_isSelfDual row nextCol)
open NormalizedIntertwining

universe u
variable {p : ℕ} [Fact p.Prime] (F E : PadicField.{u} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
  [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : Family) {n : ℕ} (i : Fin n)
attribute [local instance] SplitBC.padic_charZero
local notation "K" => F.Carrier
local notation "L" => E.Carrier
local notation "R" => CommRingCat.of K
local notation "J" => Index b n
local notation "C" => single i

/-- Product coordinates by restriction to the first block and the middle block. -/
def singleLevi : ClassicalLevi L (standardParabolic F E b C).P where
  M := (standardParabolic F E b C).M
  U := (standardParabolic F E b C).N
  decomp := (standardParabolic F E b C).split
  closed := (standardParabolic F E b C).closed
  k := (single i).width (only i)
  pos := by rw [width_single]; exact Nat.succ_pos _
  H := points F E b (n - (single i).last)
  equiv := (Levi.continuousProductEquiv (conjugation F E) (conjugation_sq F E) b C
    (continuous_conjugation F E)).symm.trans (singleEquiv i L _)

theorem singleLevi_rank : (singleLevi F E b i).k = i.val + 1 := width_single i

omit [IsScalarTower (Padic p) F.Carrier E.Carrier] in
theorem singleLevi_flag (g : points F E b n) :
    g ∈ (standardParabolic F E b C).P ↔
      (SplitBC.flag b n L (i.val + 1)).map (Matrix.toLin' g.val.val) = SplitBC.flag b n L (i.val + 1) := by
  rw [mem_standardParabolic]
  simp only [single, Finset.mem_singleton, forall_eq]

theorem singleLevi_scalar (m : (singleLevi F E b i).M) (t : Kˣ)
    (hm : m.val.val.val = Matrix.diagonal fun j : J => algebraMap K L ((t ^ (-cutLabel b C j) : Kˣ) : K)) :
    (singleLevi F E b i).equiv m =
      (Langlands.GeneralLinear.scalar (Units.map (algebraMap K L : K →* L) t), 1) := by
  have hk : key C (only i) = -1 := by simp [key, single, only, Finset.filter_singleton]
  refine Prod.ext (Units.ext ?_) (Subtype.ext (Units.ext ?_))
  · change blockMat b C m.val.val.val (only i) = Matrix.scalar _ (algebraMap K L t.val)
    rw [hm]
    ext x y
    simp only [blockMat, Matrix.submatrix_apply, Matrix.diagonal_apply,
      (blockPos_injective' (b := b) C (only i)).eq_iff, cutLabel_blockPos, hk,
      neg_neg, zpow_one, Matrix.scalar_apply]
  · change midMat b C m.val.val.val = 1
    rw [hm]
    ext x y
    simp only [midMat, Matrix.submatrix_apply, Matrix.diagonal_apply,
      (middlePos_injective (b := b) C).eq_iff, cutLabel_middlePos,
      neg_zero, zpow_zero, Units.val_one, map_one, Matrix.one_apply]

def dynamicModel : (singleLevi F E b i).DynamicModel (realization F E b n) where
  χ := flagHom F E b C
  pointP y := (flag_membership F E b C y).1
  pointM y := (flag_membership F E b C y).2.1
  pointU y := (flag_membership F E b C y).2.2
  scalar m t h := by
    apply singleLevi_scalar F E b i m t
    rw [h]
    exact flag_eval F E b C t

/-- Adjacent swaps on the first half and its mirror, or the last hyperbolic swap. -/
def reflection : Equiv.Perm J :=
  if i.val + 1 < n then
    Equiv.swap (row b i) (nextCol b i) * Equiv.swap (row b i).rev (nextCol b i).rev
  else Equiv.swap (row b i) (row b i).rev

theorem reflection_rev (x : J) : reflection b i x.rev = (reflection b i x).rev := by
  have h := SplitBC.two_mul_le_size b n
  unfold reflection
  split
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_rev,
      row, nextCol]
    split_ifs <;> (try simp only [Fin.val_rev] at *) <;> omega
  · simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_rev, row]
    split_ifs <;> (try simp only [Fin.val_rev] at *) <;> omega

theorem reflection_crosses : i.val + 1 ≤ (reflection b i (row b i)).val := by
  have h := SplitBC.two_mul_le_size b n
  unfold reflection
  split <;> simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_rev,
    row, nextCol] <;> split_ifs <;> (try simp only [Fin.val_rev, not_true_eq_false] at *) <;> omega

theorem reflection_off {j : Fin n} (hij : i ≠ j) (x : J) :
    (reflection b i x).val < j.val + 1 ↔ x.val < j.val + 1 := by
  have h := SplitBC.two_mul_le_size b n
  unfold reflection
  split <;> simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
    Fin.val_rev, row, nextCol] <;> split_ifs <;> (try simp only [Fin.val_rev] at *) <;> omega

theorem cutLabel_single (x : J) :
    cutLabel b C x = if x.val < i.val + 1 then -1 else if x.rev.val < i.val + 1 then 1 else 0 := by
  rw [cutLabel, last_single]
  simp only [single, Finset.filter_singleton, Finset.card_singleton]
  split_ifs <;> simp_all <;> omega

theorem reflection_label {j : Fin n} (hij : i ≠ j) (x : J) :
    cutLabel b (single j) (reflection b i x) = cutLabel b (single j) x := by
  simp only [cutLabel_single, ← reflection_rev, reflection_off b i hij]

def separatingPoint : points F E b n :=
  ⟨titsLift E (reflection b i), ClassicalTits.Unitary.lift_mem F E _ (reflection_rev b i)⟩

omit [IsScalarTower (Padic p) F.Carrier E.Carrier] in
theorem separatingPoint_mem (j : Fin n) :
    separatingPoint F E b i ∈ (standardParabolic F E b (single j)).P ↔ i ≠ j := by
  change titsLift E (reflection b i) ∈ (shape (cutLabel b (single j))).parabolic L ↔ _
  rw [mem_parabolic_iff L (cutLabel_monotone _)]
  constructor
  · rintro h rfl
    have hlt : cutLabel b C (row b i) < cutLabel b C (reflection b i (row b i)) := by
      rw [cutLabel_single, cutLabel_single, ite_eq_left (show (row b i).val < i.val + 1 from
        Nat.lt_succ_self _), ite_eq_right (not_lt_of_ge (reflection_crosses b i))]
      split <;> norm_num
    have he := h _ _ hlt
    rw [lift_entry, ite_eq_left rfl] at he
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) he
  · intro hij x y hxy
    rw [lift_entry, ite_eq_right]
    rintro rfl
    exact (ne_of_lt hxy) (reflection_label b i hij y).symm

/-- A standard rational maximal parabolic for each positive isotropic dimension. -/
def standardFlags (n : ℕ) : (realization F E b n).StandardFlags L (Fin n) where
  P i := (standardParabolic F E b (single i)).P
  «L» := singleLevi F E b
  model := dynamicModel F E b
  weight i := SignedUnitary.weight (b := b) (n := n) K (-cutLabel b (single i))
  factor _ := rfl
  contains i := flag_standard F E b (single i)
  separate i := ⟨separatingPoint F E b i, separatingPoint_mem F E b i⟩
  bound := (realization F E b n).root_card_le_rank.trans (by
    change splitTorusRank (chart F E b n).T ≤ Fintype.card (Fin n)
    rw [chart_rank, Fintype.card_fin])

def parabolics (n : ℕ) : ClassicalParabolics L (points F E b n) :=
  (standardFlags F E b n).coatomModels.system

def rationalParabolics (n : ℕ) : (parabolics F E b n).RationalRealization K :=
  (standardFlags F E b n).coatomModels.realization

end Langlands.Endoscopy.QuasiSplitUnitary
