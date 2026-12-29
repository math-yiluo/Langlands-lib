import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeightProducts
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLevelGrading
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalIntegral

/-! # Classical normalization products for the three integral scalars -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits ClassicalWeight LiftScalar ArchimedeanFactors
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical NNReal

variable {n : ℕ} {κ : Kind} {L M N : Levi κ n} {p q : Signed n}
  {P : Path (Weight n)} {x : L.splitCenter} {c : Weight n → L.splitCenter}
  {A T : Path (Lattice n)}

/-- The normalizing multiplier on a pair of folded and weight inversion sets. -/
def levelScalar (P : Path (Weight n)) (lam : Lattice n → ℂˣ) (B : Weight n → WallBlock)
    (z : L.splitCenter →₀ ℂ) (I : Finset (Lattice n)) (J : Finset (Weight n)) : ℂ :=
  ((∏ α ∈ I, (lam α)⁻¹ : ℂˣ) : ℂ) * ∏ β ∈ J, RelativeGrading.signedPinned P B (weightShift z) β

variable {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S U V : ParabolicPair R} {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}
  (hn : AtLevel N V) (hP : ClassicalWeight.Realizes L M N p q P x c) (hN : N.Standard)
  (ha : a.rep ∈ R.maximalCompact) (hb : b.rep ∈ R.maximalCompact)
  (hw : w.rep ∈ R.maximalCompact)
  (ha' : ActsOnCenter L p (R.toUnits a.rep).val)
  (hb' : ActsOnCenter M q (R.toUnits b.rep).val)
  (hw' : ActsOnCenter L (q.comp p) (R.toUnits w.rep).val)

include hn hP hN ha' hb' hw' in
theorem ActsOnCenter.split_direct :
    w.split V.regularElement = a.split (b.split V.regularElement) := by
  have hz : q.inverse.act N.level ∈ M.splitCenter := by
    rw [← hP.step₂.center, q.act_inverse_act]
    exact level_mem hN
  have hy : p.inverse.act (q.inverse.act N.level) ∈ L.splitCenter := by
    rw [← hP.step₁.center, p.act_inverse_act]
    exact hz
  have he : (q.comp p).inverse.act N.level = p.inverse.act (q.inverse.act N.level) := by
    apply Coroot.act_injective (q.comp p)
    rw [Signed.act_inverse_act, Coroot.act_comp, p.act_inverse_act, q.act_inverse_act]
  have hd : (q.comp p).inverse.act N.level ∈ L.splitCenter := he.symm ▸ hy
  apply Subtype.ext
  rw [w.split_eq_ad, a.split_eq_ad, b.split_eq_ad]
  change R.ad w.rep⁻¹ V.regular = R.ad a.rep⁻¹ (R.ad b.rep⁻¹ V.regular)
  rw [show V.regular = _ from hn, hw'.ad_inv hd, hb'.ad_inv hz, ha'.ad_inv hy, he]

include hn hP hN ha' hb' hw' in
theorem ActsOnCenter.crossings_direct :
    (labeling S).crossings (baseLabel S) (atLift w hw) =
      (labeling S).crossings (baseLabel S) ((atLift a ha).follow b hb) := by
  have hpos : (labeling S).pos (atLift w hw) =
      (labeling S).pos ((atLift a ha).follow b hb) := by
    change {α | α ∈ S.rootDirections.roots ∧ 0 < α (w.split V.regularElement)} =
      {α | α ∈ S.rootDirections.roots ∧ 0 < α (a.split (b.split V.regularElement))}
    rw [ActsOnCenter.split_direct hn hP hN ha' hb' hw']
  ext α
  rw [RootArrangement.Labeling.mem_crossings, RootArrangement.Labeling.mem_crossings, hpos]

namespace RootModel

variable (h : RootModel L S) (hm : AtLevel M U) (hT : ClassicalFold.Realizes L M N p q A T)
  (hL : L.Standard) (hM : M.Standard) (hp : L.Relative M p) (hq : M.Relative N q)
  (e : ℝˣ) (lam : Lattice n → ℂˣ) (B : Weight n → WallBlock)
  (Y : RootBases S) {r : ℝ≥0} (hr : r ≠ 0)

local notation "D" => h.levelGrading hm hn hP hL hM hN ha hb ha' hb' e
local notation "Ξ" => RelativeGrading.spectrum D B
local notation "C" => RelativeGrading.constants D L lam

include hT hp hq hw' in
/-- The second scalar is evaluated at the transported parameter. The direct
scalar uses the chosen representative of the composite signed permutation. -/
theorem integral_scalars (z : L.splitCenter →₀ ℂ) :
    ((Ξ).pinnedAt C Y hr a ha).scalar (h.matrices.twist e z) =
        levelScalar P lam B z T.first P.first ∧
    ((Ξ).pinnedAfter C Y hr a ha b hb).scalar (a.parameter (h.matrices.twist e z)) =
        levelScalar P lam B z T.second P.second ∧
    ((Ξ).pinnedAt C Y hr w hw).scalar (h.matrices.twist e z) =
        levelScalar P lam B z T.direct P.direct := by
  have he := (D).pinned_products B (weightShift z) (h.matrices.twist e z)
    (fun _ hβ => h.levelGrading_axis hm hn hP hL hM hN ha hb ha' hb' e B z hβ)
    hP hT hL hM hN hp hq lam
  refine ⟨he.1, he.2.1, Eq.trans ?_ he.2.2⟩
  change directionMultiplier ((Ξ).pinnedFactor C) (baseLabel S) (atLift w hw)
    ((baseLabel S).lift.parameter (h.matrices.twist e z)) = _
  rw [directionMultiplier_apply, directionMultiplier_apply,
    ActsOnCenter.crossings_direct hn hP hN ha hb hw ha' hb' hw']

end RootModel
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
