import Langlands.Endoscopy.SimultaneousTransfer.Stable
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u z
variable {F : Type u} [Field F] [TopologicalSpace F]
  {H J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] [IsAffine J.X.left]
  {θ : H ≅ H} {φ : J ≅ J} (E : Auxiliary θ φ)

/-- A continuous parameter downstairs, invariant under rational conjugations
    of the projections of an entire stable class upstairs. -/
structure StableParameter (T : Type z) [TopologicalSpace T] where
  value : rationalPoints H → T
  continuous : Continuous value
  stable : ∀ (p q : Regular φ), geometricConjugate φ p.val q.val → ∀ x,
    value ((rationalTwist θ).conj x (E.project q.val)) = value (E.project p.val)

namespace StableParameter
variable {E} {T : Type z} [TopologicalSpace T] (C : StableParameter E T)
  [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType H.X.hom] {S : Stable E}

/-- Multiplication upstairs by the pullback of a clopen indicator downstairs. -/
def cut {U : Set T} (h : IsClopen U) (f : E.testSpace S.χ) : E.testSpace S.χ := by
  let V := E.project ⁻¹' (C.value ⁻¹' U)
  have cont : Continuous E.project := continuous_rationalPointMap F E.π.hom.hom
  have hv : IsClopen V := (h.preimage C.continuous).preimage cont
  refine ⟨V.indicator f.val,
    ((⟨f.val, f.property.1⟩ : LocallyConstant (rationalPoints J) ℂ).indicator hv).isLocallyConstant,
    ?_, ?_⟩
  · intro c p
    have hc : E.project (E.includeCenter c) = 1 := by
      change E.includeCenter c ∈ E.project.ker
      rw [S.action.kernel]
      exact ⟨c, rfl⟩
    have iff : E.includeCenter c * p ∈ V ↔ p ∈ V := by
      simp only [V, Set.mem_preimage, map_mul, hc, one_mul]
    by_cases hp : p ∈ V
    · rw [Set.indicator_of_mem (iff.mpr hp), Set.indicator_of_mem hp, f.property.2.1]
    · rw [Set.indicator_of_notMem (mt iff.mp hp), Set.indicator_of_notMem hp, mul_zero]
  · obtain ⟨K, compact, bound⟩ := f.property.2.2
    refine ⟨K, compact, fun p ne => bound p ?_⟩
    intro hp
    apply ne
    by_cases hvp : p ∈ V
    · exact (Set.indicator_of_mem hvp _).trans hp
    · exact Set.indicator_of_notMem hvp _

variable [IsAffineHom H.X.hom] (s : S.Converges)

theorem orbital {U : Set T} (h : IsClopen U) (f : E.testSpace S.χ) (p : Regular φ)
    [Decidable (C.value (E.project p.val) ∈ U)] :
    (S.tests s).orbital p (C.cut (S := S) h f) =
      if C.value (E.project p.val) ∈ U then (S.tests s).orbital p f else 0 := by
  change (∑ q ∈ (S.representatives p).reps, S.normalized s q) (C.cut (S := S) h f) =
    if C.value (E.project p.val) ∈ U then (∑ q ∈ (S.representatives p).reps, S.normalized s q) f else 0
  rw [LinearMap.sum_apply, LinearMap.sum_apply,
    ← show (∑ _q ∈ (S.representatives p).reps, (0 : ℂ)) = 0 from Finset.sum_const_zero,
    ← Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl
  intro q hq
  have eq : E.restriction S.χ S.action q (S.projection q) (C.cut (S := S) h f) =
      if C.value (E.project p.val) ∈ U then E.restriction S.χ S.action q (S.projection q) f else 0 := by
    funext t
    induction t using Quotient.inductionOn with
    | _ x =>
      have iff : S.action.act x q.val ∈ E.project ⁻¹' (C.value ⁻¹' U) ↔ C.value (E.project p.val) ∈ U := by
        simp only [Set.mem_preimage, S.action.projects, C.stable p q ((S.representatives p).stable q hq)]
      split
      · next hp => exact Set.indicator_of_mem (iff.mpr hp) f.val
      · next hp => exact Set.indicator_of_notMem (mt iff.mp hp) f.val
  change sqrtDiscriminant θ (E.project q.val) •
    (∫ t, E.restriction S.χ S.action q (S.projection q) (C.cut (S := S) h f) t ∂(S.measures q).ν) = _
  rw [eq]
  split
  · rfl
  · simp

end StableParameter
end Langlands.Endoscopy.SimultaneousTransfer
