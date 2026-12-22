import Langlands.Endoscopy.Weighted.CoverAgreement
import Langlands.Endoscopy.Weighted.CentralProjection.ClassSumProof
import Langlands.Endoscopy.Weighted.CentralProjection.NormalizedHaarProof
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Transport of quotient measures through the central covering charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

open MeasureTheory QuotientIntegration SimultaneousTransfer RationalLie
open scoped ENNReal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w x y z

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {T T' : Subgroup G}

/-- The quotient map represented by `g ↦ l * α g`. -/
structure QuotientMotion (T T' : Subgroup G) where
  α : G ≃ₜ* G
  l : G
  mem : ∀ g, l * α g * l⁻¹ ∈ T' ↔ g ∈ T

namespace QuotientMotion

variable (B : QuotientMotion T T')

def conjugate : G ≃ₜ* G where
  toMulEquiv := B.α.toMulEquiv.trans (MulAut.conj B.l)
  continuous_toFun := by
    change Continuous fun g => B.l * B.α g * B.l⁻¹
    fun_prop
  continuous_invFun := by
    change Continuous fun g => B.α.symm (B.l⁻¹ * g * B.l)
    fun_prop

def onSubgroup : T ≃ₜ* T' := subgroupContinuousMulEquiv B.conjugate _ _ B.mem

def onQuotient : LeftQuotient T ≃ₜ LeftQuotient T' :=
  Homeomorph.Quotient.congr B.conjugate.toHomeomorph (by
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change y * x⁻¹ ∈ T ↔ B.conjugate y * (B.conjugate x)⁻¹ ∈ T'
    rw [← map_inv, ← map_mul]
    exact (B.mem _).symm)

def move : LeftQuotient T ≃ₜ LeftQuotient T' := B.onQuotient.trans (rightTranslate _ B.l)

theorem move_mk (g : G) : B.move (Quotient.mk _ g) = Quotient.mk _ (B.l * B.α g) := by
  change Quotient.mk _ (B.l * B.α g * B.l⁻¹ * B.l) = _
  rw [inv_mul_cancel_right]

variable [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] {dg : Measure G}

theorem preserves [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    (m : OrbitMeasure dg T) (n : OrbitMeasure dg T')
    (hm : CompactUnit m.dh) (hn : CompactUnit n.dh) (hα : dg.map B.α = dg) :
    MeasurePreserving B.move m.ν n.ν := by
  have : LocallyCompactSpace T' := n.closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology T' := n.closed.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have he := measurePreserving_of_largestCompact B.onSubgroup _ _ hm hn
  have hg : dg.map B.conjugate = dg := by
    have ha : Measurable B.α := B.α.continuous.measurable
    change dg.map ((· * B.l⁻¹) ∘ ((B.l * ·) ∘ B.α)) = dg
    rw [← Measure.map_map (measurable_mul_const _) ((measurable_const_mul _).comp ha),
      ← Measure.map_map (measurable_const_mul _) ha, hα, map_mul_left_eq_self,
      map_mul_right_eq_self]
  have hp := isCompatible_map_equiv B.conjugate _ _ B.onSubgroup (fun _ => rfl)
    B.onQuotient (fun _ => rfl) dg m.dh m.ν m.compat
  simp only [hg, he.map_eq] at hp
  have hq : MeasurePreserving B.onQuotient m.ν n.ν :=
    ⟨B.onQuotient.continuous.measurable, hp.unique n.closed n.compat⟩
  exact (n.compat.right_invariant B.l).comp hq

variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] {j : H →* G} {S S' : Subgroup H} {a a' : G}
  (C : QuotientMotion S S')
  (hs : IsStabilizer j T S a) (hs' : IsStabilizer j T' S' a')
  (ha : B.l * B.α a = a' * j C.l) (hj : ∀ h, B.α (j h) = j (C.α h))

omit [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace H] [BorelSpace H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] in
include ha hj in
theorem square : B.move ∘ chart hs = chart hs' ∘ C.move := by
  funext q
  induction q using Quotient.inductionOn with
  | _ h =>
    simp only [Function.comp_apply, chart_mk, move_mk, map_mul, hj]
    rw [← mul_assoc, ha, mul_assoc]

include hs hs' ha hj in
/-- The two covering measures inherit the change of variables by
    restricting the ambient measures to the ranges of the two charts. -/
theorem on_cover (hcont : Continuous j)
    {μ : Measure (LeftQuotient T)} {μ' : Measure (LeftQuotient T')}
    {ν : Measure (LeftQuotient S)} {ν' : Measure (LeftQuotient S')}
    (h : NormalizedHaar.{w,u,x,v,y,z} j T S a μ ν)
    (h' : NormalizedHaar.{w,u,x,v,y,z} j T' S' a' μ' ν')
    (he : MeasurePreserving B.move μ μ') :
    MeasurePreserving C.move ν ν' := by
  obtain ⟨p⟩ := normalizedHaar j T S a μ ν hs h
  obtain ⟨p'⟩ := normalizedHaar j T' S' a' μ' ν' hs' h'
  obtain ⟨ho, hp⟩ := matched_chart hcont p hs
  obtain ⟨ho', hp'⟩ := matched_chart hcont p' hs'
  have hc := B.square C hs hs' ha hj
  have hr : B.move ⁻¹' Set.range (chart hs') = Set.range (chart hs) := by
    ext g
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨r, rfl⟩ := C.move.surjective q
      exact ⟨r, B.move.injective ((congrFun hc r).trans hq)⟩
    · rintro ⟨q, rfl⟩
      exact ⟨C.move q, (congrFun hc q).symm⟩
  refine ⟨C.move.continuous.measurable, ho'.measurableEmbedding.map_injective ?_⟩
  rw [Measure.map_map ho'.continuous.measurable C.move.continuous.measurable, ← hc,
    ← Measure.map_map he.measurable ho.continuous.measurable, hp, hp', ← he.map_eq,
    Measure.restrict_map he.measurable ho'.measurableEmbedding.measurableSet_range, hr]

end QuotientMotion
end Langlands.Endoscopy.Weighted.CentralProjection
