import Langlands.Representation.RealReductive.CuspidalStagesEquivalence
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsParameterTraceDual

/-! # The weakly negative chamber of the full cuspidal parabolic -/

noncomputable section
namespace Langlands.RealReductive
open private refined_nilradical from
  Langlands.Representation.RealReductive.CuspidalStagesEquivalence
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

namespace ParabolicPair

variable {Q : ParabolicPair R} (h : P.splitPart = Q.splitPart)

/-- Identify restricted weights of pairs with the same split part. -/
def splitWeightEquiv : Module.Dual ℝ P.splitPart ≃ₗ[ℝ] Module.Dual ℝ Q.splitPart :=
  (LinearEquiv.ofEq _ _ h.symm).dualMap

theorem rootSpace_splitWeightEquiv (α : Module.Dual ℝ P.splitPart) :
    Q.rootSpace (splitWeightEquiv h α) = P.rootSpace α := by
  ext X
  rw [Q.mem_rootSpace,P.mem_rootSpace]
  exact ⟨fun ⟨hx,he⟩ => ⟨hx,fun T => he (LinearEquiv.ofEq _ _ h T)⟩,
    fun ⟨hx,he⟩ => ⟨hx,fun T => he (LinearEquiv.ofEq _ _ h.symm T)⟩⟩

theorem isRoot_splitWeightEquiv {α : Module.Dual ℝ P.splitPart} (ha : P.IsRoot α) :
    Q.IsRoot (splitWeightEquiv h α) := by
  exact ⟨(map_ne_zero_iff _ (splitWeightEquiv h).injective).mpr ha.1,
    by rw [rootSpace_splitWeightEquiv]; exact ha.2⟩

theorem isTraceDual_splitWeightEquiv {α : Module.Dual ℝ P.splitPart} {H : P.splitPart}
    (hh : P.IsTraceDual α H) :
    Q.IsTraceDual (splitWeightEquiv h α) (LinearEquiv.ofEq _ _ h H) :=
  fun T => hh (LinearEquiv.ofEq _ _ h.symm T)

theorem IsTraceDual.negate {α : Module.Dual ℝ P.splitPart} {H : P.splitPart}
    (hh : P.IsTraceDual α H) : P.IsTraceDual (-α) (-H) := by
  intro T
  change traceForm (-(H : 𝔸)) (T : 𝔸) = -α T
  rw [← neg_one_smul ℝ (H : 𝔸), traceForm_smul_left, hh T, neg_one_mul]

/-- A parabolic containing the root spaces selected by the negative real
exponent in its nilradical lies in the weakly negative chamber. -/
theorem nonpositive_of_negative_roots {ν : P.ComplexDual}
    (hneg : ∀ α, P.IsRoot α → ∀ H, P.IsTraceDual α H → (ν H).re < 0 → P.rootSpace α ≤ P.nilradical)
    (α : Module.Dual ℝ P.splitPart) (ha : α ∈ P.positiveRoots)
    (H : P.splitPart) (hh : P.IsTraceDual α H) : (ν H).re ≤ 0 := by
  by_contra! hp
  have hn := P.isRoot_neg ha.1
  have hno : -α ∉ P.positiveRoots := by
    intro h
    have ht := h.2
    rw [LinearMap.neg_apply,neg_pos] at ht
    exact (not_lt_of_ge ha.2.le) ht
  have hle := hneg (-α) hn (-H) hh.negate (by rw [map_neg,Complex.neg_re]; exact neg_lt_zero.mpr hp)
  have hd : Disjoint (P.rootSpace (-α)) P.nilradical := P.iSupIndep_rootSpace.disjoint_biSup hno
  exact hn.2 (le_bot_iff.mp (by
    intro x hx
    exact (Submodule.mem_bot ℝ).mpr (Submodule.disjoint_def.mp hd x hx (hle hx))))

end ParabolicPair

namespace CuspidalInductionStages
open ParabolicPair
variable {δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  (d : CuspidalInductionStages P δ ν)

local notation "F" => d.fullParabolic

theorem refining_nilradical_le_full : d.refiningParabolic.nilradical ≤ (F).nilradical := by
  rw [← refined_nilradical d, refinement_nilradical]
  exact le_sup_right

theorem full_negative_rootSpace (α : Module.Dual ℝ (F).splitPart) (ha : (F).IsRoot α)
    (H : (F).splitPart) (hh : (F).IsTraceDual α H) (hn : (d.fullExponent H).re < 0) :
    (F).rootSpace α ≤ d.refiningParabolic.nilradical := by
  let Y := LinearEquiv.ofEq _ _ d.fullSplitPart H
  have hy : (ν Y).re < 0 := by rw [← d.fullExponentRestriction H Y rfl]; exact hn
  rw [d.negRealExponent.2.2, ← rootSpace_splitWeightEquiv d.fullSplitPart α]
  exact le_iSup_of_le (splitWeightEquiv d.fullSplitPart α) (le_iSup_of_le
    ⟨isRoot_splitWeightEquiv d.fullSplitPart ha,Y,isTraceDual_splitWeightEquiv d.fullSplitPart hh,hy⟩
    le_rfl)

theorem full_nonpositive (α : Module.Dual ℝ (F).splitPart) (ha : α ∈ (F).positiveRoots)
    (H : (F).splitPart) (hh : (F).IsTraceDual α H) : (d.fullExponent H).re ≤ 0 :=
  nonpositive_of_negative_roots (fun a h Y hY hn =>
    (d.full_negative_rootSpace a h Y hY hn).trans d.refining_nilradical_le_full) α ha H hh

end CuspidalInductionStages
end Langlands.RealReductive
