import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWingTempered
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviSplit
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenDual
import Langlands.Endoscopy.Classical.TitsEvenActionRelative

/-! # A split orthogonal plane as the last general linear coordinate -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura MeasureTheory SplitBC ArchimedeanGLFactor
open SelfDualBlocks ClassicalTits.Even.Chart
open EvenOrthogonal.MatrixModel (Coord mid)
open scoped _root_.Matrix

universe w
variable {m : ℕ} (c : EvenOrthogonal.Cuts m)

private theorem finish_label (x : Coord m) :
    (cutLabel .sp c.widen x ≤ 0 ∧ cutLabel .sp c.finish x = cutLabel .sp c.widen x - 1) ∨
    (0 ≤ cutLabel .sp c.widen x ∧ cutLabel .sp c.finish x = cutLabel .sp c.widen x + 1) := by
  rcases ComplexClassical.coord_cases .sp x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h, h'⟩
  · left
    rw [cutLabel_finish, cutLabel_widen]
    have := Finset.card_filter_le c.ends (· ≤ i.val)
    omega
  · right
    rw [cutLabel_isSelfDual c.widen, cutLabel_isSelfDual c.finish, cutLabel_finish, cutLabel_widen]
    have := Finset.card_filter_le c.ends (· ≤ i.val)
    omega
  · exact (ComplexClassical.sp_not_middle x h h').elim

/-- The label of the block added on completion. -/
def planeEnd : c.finish.ends := ⟨m+1, Finset.mem_insert_self _ _⟩

theorem planeEnd_start : c.finish.start (planeEnd c) = c.last := by
  change ((insert (m + 1) c.ends).filter (· < m + 1)).sup id = c.ends.sup id
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hi, hi'⟩ => hi.resolve_left (ne_of_lt hi'),
    fun hi => ⟨Or.inr hi, Nat.lt_succ_of_le (c.bounds i hi).2⟩⟩

theorem planeEnd_width (hc : c.last = m) : c.finish.width (planeEnd c) = 1 := by
  rw [EvenOrthogonal.Cuts.width, planeEnd_start, hc]
  exact Nat.add_sub_cancel_left m 1

section Chart

variable {K : Type} [RCLike K] [IsModuleTopology ℝ (evenMat m K)]
    (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)

/-- The SO Levi in the original flag, with its residual split plane left uncut. -/
abbrev splitEvenPair :=
  (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair

theorem splitEven_levis_eq (hc : c.last = m) :
    (splitEvenPair c hp).leviSubgroup = (specialWingPair c hp).leviSubgroup := by
  ext g
  rw [specialWingPair, special_levi m true K hp (by simp) _ (cutLabel_isSelfDual c.finish)]
  refine ⟨fun hg x y hxy => ?_, fun hg => ?_⟩
  · have hb := (special_levi m true K hp (by simp) _ (evenPerm_widen m true c) g).mp hg
    by_cases he : cutLabel .sp c.widen x = cutLabel .sp c.widen y
    · have hx : cutLabel .sp c.widen x = 0 := by
        rcases finish_label c x with h | h <;> rcases finish_label c y with k | k <;> omega
      obtain ⟨i, rfl⟩ := LeviBlocks.exists_middlePos_of_cutLabel c.widen hx
      obtain ⟨j, rfl⟩ := LeviBlocks.exists_middlePos_of_cutLabel c.widen (he.symm.trans hx)
      obtain ⟨u, rfl⟩ := (resCoord c).surjective i
      obtain ⟨v, rfl⟩ := (resCoord c).surjective j
      have huv : u ≠ v := fun h => hxy (by rw [h])
      let a : (splitEvenPair c hp).leviSubgroup := ⟨g, hg⟩
      let hr : true = false → ∀ z : K, star z = z := fun e => absurd e (by decide)
      obtain ⟨⟨b, t⟩, ha⟩ := (evenLeviEquiv c true hp hr).surjective a
      have hentry := evenLeviEquiv_apply_middlePos c true hp hr b t u v
      rw [ha] at hentry
      exact hentry.trans (evenSO_plane_apply_of_ne _ (Nat.sub_eq_zero_of_le hc.ge) t.property huv)
    · exact hb x y he
  · apply (special_levi m true K hp (by simp) _ (evenPerm_widen m true c) g).mpr
    intro x y hxy
    apply hg
    rcases finish_label c x with h | h <;> rcases finish_label c y with k | k <;> omega

/-- Read the original SO Levi in completed GL coordinates. -/
def planeProductEquiv (hc : c.last = m) : c.finish.Blocks K ≃ₜ* (splitEvenPair c hp).leviSubgroup :=
  wingLeviEquiv c _ le_rfl inf_le_left fun g => by
    rw [splitEven_levis_eq c hp hc]
    exact special_levi m true K hp (by simp) _ (cutLabel_isSelfDual c.finish) g

theorem planeProductEquiv_apply (hc : c.last = m) (a : c.finish.Blocks K) :
    (planeProductEquiv c hp hc a).val.val = wingMatrix c a := rfl

private theorem det_single {k : ℕ} (hk : k = 1) (a : Matrix (Fin k) (Fin k) K) (i : Fin k) :
    a.det = a i i := by
  subst k
  rw [Matrix.det_fin_one, Subsingleton.elim i 0]

/-- The determinant in the final block reads the first diagonal entry of the plane. -/
theorem planeProductEquiv_det (hc : c.last = m) (a : c.finish.Blocks K) :
    (a (planeEnd c)).val.det = (planeProductEquiv c hp hc a).val.val.val (mid m) (mid m) := by
  let i : Fin (c.finish.width (planeEnd c)) := ⟨0, by rw [planeEnd_width c hc]; decide⟩
  have hi : blockPos .sp c.finish (planeEnd c) i = mid m := by
    apply Fin.ext
    rw [LeviBlocks.blockPos_val, planeEnd_start, hc]
    rfl
  rw [det_single (planeEnd_width c hc) _ i, ← hi, planeProductEquiv_apply]
  exact (LeviBlocks.leviHom_blockPos c.finish a 1 _ i i).symm

theorem planeProduct_compact (hc : c.last = m) (g : (splitEvenPair c hp).leviSubgroup)
    (hg : g ∈ (splitEvenPair c hp).leviGroup.maximalCompact) (i : c.finish.ends) :
    star ((planeProductEquiv c hp hc).symm g i).val *
      ((planeProductEquiv c hp hc).symm g i).val = 1 := by
  obtain ⟨a, rfl⟩ := (planeProductEquiv c hp hc).surjective g
  rw [ContinuousMulEquiv.symm_apply_apply]
  rw [ParabolicPair.leviGroup_maximalCompact, Subgroup.mem_subgroupOf,
    RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self] at hg
  exact (leviHom_star_mul_self .sp c.finish a 1 hg).1 i

end Chart

section Real

local notation "hp" => isPositive_ofStar_realMatrix (size SplitBC.Family.sp (m+1))
local notation "P" => splitEvenPair c hp

theorem planeProduct_exists_realProductParameter (hc : c.last = m)
    (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0,w} (P).leviSubgroup) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    [MeasurableSpace (P).leviGroup.zeroGroup] [BorelSpace (P).leviGroup.zeroGroup]
    (μ : Measure (P).leviGroup.zeroGroup) [μ.IsHaarMeasure] (ht : IsTempered (P).leviGroup π μ) :
    ∃ φ, IsRealProductParameter (planeProductEquiv c hp hc) π φ := by
  refine exists_realProductParameter (P).leviGroup hGL (planeProductEquiv c hp hc) ?_ π hu hi μ ht
  intro g hg i
  apply ((generalLinearStructure (c.finish.width i)).1.1 _).2
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact planeProduct_compact c hp hc g hg i

end Real

section Complex

local notation "hp" => isPositive_ofStar_complexMatrix (size SplitBC.Family.sp (m+1))
local notation "P" => splitEvenPair c hp

theorem planeProduct_exists_complexProductParameter (hc : c.last = m)
    (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0,w} (P).leviSubgroup) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    [MeasurableSpace (P).leviGroup.zeroGroup] [BorelSpace (P).leviGroup.zeroGroup]
    (μ : Measure (P).leviGroup.zeroGroup) [μ.IsHaarMeasure] (ht : IsTempered (P).leviGroup π μ) :
    ∃ χ, IsComplexProductParameter (planeProductEquiv c hp hc) π χ := by
  refine exists_complexProductParameter (P).leviGroup hGL (planeProductEquiv c hp hc) ?_ π hu hi μ ht
  exact fun g hg i => ((generalLinearStructure (c.finish.width i)).2.1.1 _).2
    (planeProduct_compact c hp hc g hg i)

end Complex

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
