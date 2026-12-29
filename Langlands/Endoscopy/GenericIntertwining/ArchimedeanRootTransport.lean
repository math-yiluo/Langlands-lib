import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalRoots
import Langlands.Endoscopy.Classical.TitsCompatibilityProof

/-! # Transport of the three level tests by classical representatives -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits ClassicalWeight LiftScalar
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical

variable {n : ℕ} {κ : Kind} {L M N : Levi κ n} {p q : Signed n} {K : Type*} [RCLike K]
local notation "Mat" => Matrix (Coord κ n) (Coord κ n) K

/-- The representative acts by the prescribed signed permutation on the
differentials of central cocharacters. This only concerns the source centre. -/
def ActsOnCenter (L : Levi κ n) (p : Signed n) (g : Mat) : Prop :=
  ∀ y ∈ L.splitCenter, g * splitMatrix κ K y = splitMatrix κ K (p.act y) * g

theorem ActsOnCenter.of_support {g : Mat} (hp : p.valid κ)
    (hg : ∀ i j, g i j ≠ 0 → row κ p j = i) : ActsOnCenter L p g := by
  intro y _
  ext i j
  rw [splitMatrix, splitMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : g i j = 0
  · rw [hij, zero_mul, mul_zero]
  rw [← hg i j hij, exponent_act_row hp, mul_comm]

theorem ActsOnCenter.of_matrix {g : Mat} (hp : p.valid κ)
    (hg : g = matrix κ K p) : ActsOnCenter L p g := by
  apply of_support hp
  intro i j hij
  by_contra h
  exact hij (by rw [hg, matrix]; exact ite_eq_right h)

variable [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S U V : ParabolicPair R} {a : WeylLift S U} {b : WeylLift U V}
  {P : Path (Weight n)} {x : L.splitCenter} {c : Weight n → L.splitCenter}

theorem ActsOnCenter.ad_inv {g : G} (h : ActsOnCenter L p (R.toUnits g).val)
    {y : ClassicalTits.Lattice n} (hy : p.inverse.act y ∈ L.splitCenter) :
    R.ad g⁻¹ (splitMatrix κ K y) = splitMatrix κ K (p.inverse.act y) := by
  have he := h _ hy
  rw [p.act_inverse_act] at he
  rw [RealReductiveGroup.ad_apply, map_inv, inv_inv, mul_assoc, ← he, ← mul_assoc,
    Units.inv_mul, one_mul]

namespace RootModel

private theorem back_mem {f : Weight n →+ Weight n} (ht : Transport L M p f)
    {y : ClassicalTits.Lattice n} (hy : y ∈ M.splitCenter) : p.inverse.act y ∈ L.splitCenter := by
  rw [← ht.center, p.act_inverse_act]
  exact hy

variable (h : RootModel L S) (hm : AtLevel M U) (hn : AtLevel N V)
  (hP : ClassicalWeight.Realizes L M N p q P x c)
  (hL : L.Standard) (hM : M.Standard) (hN : N.Standard)
  (ha : a.rep ∈ R.maximalCompact) (hb : b.rep ∈ R.maximalCompact)
  (ha' : ActsOnCenter L p (R.toUnits a.rep).val)
  (hb' : ActsOnCenter M q (R.toUnits b.rep).val)

/-- Transport the regular elements back to the source before reading their signs. -/
def rays : P.Rays (labeling S) (baseLabel S) (atLift a ha) ((atLift a ha).follow b hb) := by
  refine h.readsRoots.rays hP hL hM hN ha hb (h.regular hL) ?_ ?_
  · have hy := back_mem hP.step₁ (level_mem hM)
    apply Subtype.ext
    rw [a.split_eq_ad, h.matrices.coe_eval hy]
    change R.ad a.rep⁻¹ U.regular = _
    rw [show U.regular = _ from hm, ha'.ad_inv hy]
  · have hz := back_mem hP.step₂ (level_mem hN)
    have hy := back_mem hP.step₁ hz
    apply Subtype.ext
    rw [a.split_eq_ad, b.split_eq_ad, h.matrices.coe_eval hy]
    change R.ad a.rep⁻¹ (R.ad b.rep⁻¹ V.regular) = _
    rw [show V.regular = _ from hn, hb'.ad_inv hz, ha'.ad_inv hy]

/-- The relative grading for specified positive degrees and signed scales. -/
def grading (degree : Weight n → ℕ+) (scale : Module.Dual ℝ S.splitPart → ℝˣ) :
    RelativeGrading (atLift a ha) ((atLift a ha).follow b hb) P :=
  ⟨h.rays hm hn hP hL hM hN ha hb ha' hb', degree, scale⟩

end RootModel

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
