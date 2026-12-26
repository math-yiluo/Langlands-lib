import Langlands.Endoscopy.Weighted.CoverWeightedMotion
import Langlands.Endoscopy.Weighted.TwistExpansion
import Langlands.Endoscopy.Weighted.CoverLieProjectionProof
import Langlands.Endoscopy.Weighted.QuotientUnitTransport

/-! # Recovering stabilizer measures from the transported covering quotients -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection.QuotientMotion
open MeasureTheory QuotientIntegration RationalLie SimultaneousTransfer
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {T T' : Subgroup G} (B : QuotientMotion T T')
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] {dg : Measure G} [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (m : OrbitMeasure dg T) (n : OrbitMeasure dg T')

/-- When the motion preserves the given quotient measures, the corrected
subgroup map transports the compatible Haar measures on the stabilizers. -/
theorem map_subgroup (K : Subgroup G) (ho : IsOpen (K : Set G)) (hk : dg (K : Set G) = 1)
    (hK : ∀ g, B.α g ∈ K ↔ g ∈ K) (h : MeasurePreserving B.move m.ν n.ν) :
    m.dh.map B.onSubgroup = n.dh := by
  have hα : dg.map B.α = dg := by
    apply map_haar_of_unit_mul B.α dg dg K ho.measurableSet 1
    · rw [show B.α ⁻¹' (K : Set G) = (K : Set G) from Set.ext hK, hk, one_mul]
    · rw [hk, one_mul]
  have hg : dg.map B.conjugate = dg := by
    have ha : Measurable B.α := B.α.continuous.measurable
    change dg.map ((· * B.l⁻¹) ∘ ((B.l * ·) ∘ B.α)) = dg
    rw [← Measure.map_map (measurable_mul_const _) ((measurable_const_mul _).comp ha),
      ← Measure.map_map (measurable_const_mul _) ha, hα, map_mul_left_eq_self,
      map_mul_right_eq_self]
  have hq : m.ν.map B.onQuotient = n.ν := by
    apply (rightTranslate T' B.l).measurableEmbedding.map_injective
    rw [Measure.map_map (rightTranslate T' B.l).continuous.measurable
      B.onQuotient.continuous.measurable, (n.compat.right_invariant B.l).map_eq]
    exact h.map_eq
  have hp := isCompatible_map_equiv B.conjugate _ _ B.onSubgroup (fun _ => rfl)
    B.onQuotient (fun _ => rfl) dg m.dh m.ν m.compat
  rw [hg, hq] at hp
  have : LocallyCompactSpace T' := n.closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology T' := n.closed.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have : (m.dh.map B.onSubgroup).IsHaarMeasure := B.onSubgroup.isHaarMeasure_map m.dh
  have : (m.dh.map B.onSubgroup).IsMulRightInvariant := isMulRightInvariant_map B.onSubgroup m.dh
  refine map_haar_of_unit_mul B.onSubgroup m.dh n.dh (Subtype.val ⁻¹' (K : Set G))
    (ho.preimage continuous_subtype_val).measurableSet (n.ν (compactOpenQuotientOrbit T' ⟨K, ho⟩)) ?_
    ((n.compat.measure_openSubgroup_eq_mul n.closed ⟨K, ho⟩).symm.trans hk)
  rw [← Measure.map_apply (show Measurable (B.onSubgroup : T → T') from
    B.onSubgroup.continuous.measurable)
    (ho.preimage continuous_subtype_val).measurableSet]
  exact (hp.measure_openSubgroup_eq_mul n.closed ⟨K, ho⟩).symm.trans hk

end Langlands.Endoscopy.Weighted.CentralProjection.QuotientMotion

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{0,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,w',0} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))}

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

variable [IsAffineHom M.X.hom]

/-- Equivariance of the specified stabilizer measures on the covering
group under all corrected motions linking two representatives. -/
def MotionInvariant (Z : A.CoverCells D) (m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))) : Prop :=
  ∀ (E : WeightedMotion Z) (c c' : X₀.I) (b : rationalPoints Cv.leviSc)
    (hb : rationalPoints.map Cv.iR b • E.motion.φ (X₀.image c) = X₀.image c'),
    (m c).dh.map (E.motion.motion (rationalPoints.map Cv.iR b) hb).onSubgroup = (m c').dh

variable {y : Fin n} {R : ∀ x, ClassChart B₀ y x}

omit [IsAffineHom M.X.hom] [CharZero F] in
theorem ClassChart.NormalizedAt.motionInvariant (h : ClassChart.NormalizedAt R m)
    (hu : ∀ x, CompactUnit (R x).orbit.dh) (Z : A.CoverCells D) : MotionInvariant Z m := by
  intro E c c' b hb
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F Cv.cover
  let := rationalPoint_locallyCompactSpace F Cv.cover
  let := rationalPoint_secondCountableTopology F Cv.cover
  let := haar_right Cv.group (groupHaar D.S)
  have : Smooth D.S.group.X.hom := D.reductive.smooth
  apply (E.motion.motion (rationalPoints.map Cv.iR b) hb).map_subgroup (m c) (m c')
    D.S.integralPoints D.S.isOpen_integralPoints_localField (groupHaar_self D.S)
  · intro g
    change E.motion.β g ∈ D.S.integralPoints ↔ g ∈ D.S.integralPoints
    rw [D.level, ← Cv.level, Subgroup.mem_comap, Subgroup.mem_comap, ← E.motion.group, E.motion.level]
  obtain ⟨p, hp⟩ := D.exists_projection coverLieProjection
  obtain ⟨⟨x,u⟩, rfl⟩ := (B₀.index y).surjective c
  obtain ⟨⟨x',u'⟩, rfl⟩ := (B₀.index y).surjective c'
  have hs (x : J y) (v : (B₀.R y).orbit x) :=
    chart_stabilizer B₀ y x (R x).r (R x).Y hp (R x).lifts v
  have hv (x : J y) (v : (B₀.R y).orbit x) :=
    (chart_point B₀ y x (R x).r (R x).Y hp (R x).lifts v).symm
  exact E.motion.preserves _ hb ((R x).atRep u) ((R x').atRep u') hp
    (hv x u) (hv x' u') Cv.isCover.isConnectedReductive (hu x) (hu x')
    (hs x u) (hs x' u') (h x u) (h x' u')

end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
