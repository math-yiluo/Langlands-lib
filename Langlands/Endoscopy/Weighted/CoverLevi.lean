import Langlands.Endoscopy.Weighted.CoverFamily
import Langlands.Endoscopy.Weighted.LeviCoverGenerationProof
import Langlands.GroupScheme.Rational.SplitTorusImage
import Langlands.GroupScheme.Rational.PositiveLeviCentralizer
import Langlands.GroupScheme.Rational.TorusCentralizerFactorization
import Langlands.GroupScheme.SimplyConnected.SplitTorusCentralizerDerivedGeometricReduction

/-! # Levi subgroups in the rational covering charts -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w w' k a b d e l s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  (A : CentralizerArrangement.{u,v,w,w'} L)

attribute [local instance] centralizerFinite

include A in
/-- A split torus mapping into the Levi can have a kernel. Factor it
through a split subtorus in the Levi while retaining its centralizer. -/
theorem splitCentralizer :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (a : S.toGrp ⟶ P.D),
      IsSplitSubtorus a ∧ (torusCentralizer a).IsRepresentedBy (L.l ≫ L.p) := by
  have h : (torusCentralizer (A.V.fM ≫ L.l ≫ L.p)).IsRepresentedBy (L.l ≫ L.p) := by
    rw [A.V.inLevi]
    exact A.V.centralizer
  have hc := isCentral_of_range_le_torusCentralizer h.1 h.2.le
  obtain ⟨S, q, a, ha, he, hcen⟩ := A.V.split.exists_factor_isSplitSubtorus A.V.fM
  have hj := A.V.split.isClosedSubgroup_torusCentralizer _ h
  refine ⟨S, a ≫ L.l ≫ L.p, ⟨ha.1, ha.2.comp hj⟩, h.1, le_antisymm ?_ ?_⟩
  · exact IsCentral.range_le_torusCentralizer_comp a (hcen hc) _
  · refine (torusCentralizer_le_of_factor _ _ q ?_).trans h.2.ge
    rw [← Category.assoc, he]

include A in
/-- All three covering group facts at the Levi of the arrangement. -/
theorem coverGroup (Cv : CentralizerCover L) :
    let j := rationalPoints.map (Cv.πD ≫ Cv.d)
    let r := rationalPoints.map (L.l ≫ L.p)
    j.range.Normal ∧ (rationalPoints.map Cv.πR).range = j.range.comap r ∧
    GeneratesModuloCover j r.range := by
  have : Smooth Cv.cover.X.hom := Cv.group.smooth
  obtain ⟨S, a, ha, hi⟩ := splitCentralizer A
  obtain ⟨c, hc⟩ := Cv.exists_common_cocharacter A.V
  have hj := isSplitTorus_gm.isClosedSubgroup_torusCentralizer c hc
  obtain ⟨hn, hi', -, hg⟩ := leviCoverGeneration Cv.d Cv.πD Cv.isCover a ha _ _ _ hi hj
    Cv.leviMap.symm Cv.representsR.2
  exact ⟨hn, hi', hg⟩

variable {A} {X₀ : Cv.Representatives.{u,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,u,e,l} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {y : Fin n} {x : J y} (R : ClassChart B₀ y x)

namespace ClassChart

/-- Realize the two groups of the refinement by the Levi and its
preimage. The equivariant vector embedding specifies the original Lie
point and may include a fixed central shift. -/
structure LeviCoordinates where
  levi : (B₀.R y).R ≃* rationalPoints L.R
  sc : (B₀.R y).S ≃* rationalPoints Cv.leviSc
  map : ∀ g, levi ((B₀.R y).π g) = rationalPoints.map Cv.πR (sc g)
  incl : ∀ g, R.r g = rationalPoints.map (L.l ≫ L.p) (levi g)
  embed : (B₀.R y).V ↪ Space L.R
  equivariant : ∀ g v, embed (g • v) = levi g • embed v
  point : R.Y = Lie.targetMapLieHom (L.l ≫ L.p) F (embed ((B₀.R y).X x))

namespace LeviCoordinates

variable {R} (E : R.LeviCoordinates)

include E in
theorem range : R.r.range = (rationalPoints.map (L.l ≫ L.p)).range := by
  ext t
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨E.levi g, (E.incl g).symm⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨g, rfl⟩ := E.levi.surjective g
    exact ⟨g, E.incl g⟩

include E in
theorem image (A : CentralizerArrangement.{u,v,w,w'} L) :
    (B₀.R y).π.range = (rationalPoints.map (Cv.πD ≫ Cv.d)).range.comap R.r := by
  have hi := (coverGroup A Cv).2.1
  ext t
  rw [Subgroup.mem_comap, E.incl, ← Subgroup.mem_comap, ← hi]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨E.sc g, (E.map g).symm⟩
  · rintro ⟨g, hg⟩
    obtain ⟨g, rfl⟩ := E.sc.surjective g
    exact ⟨g, E.levi.injective ((E.map g).trans hg)⟩

include E in
theorem generates (A : CentralizerArrangement.{u,v,w,w'} L) :
    GeneratesModuloCover (rationalPoints.map (Cv.πD ≫ Cv.d)) R.r.range := by
  rw [E.range]
  exact (coverGroup A Cv).2.2

include E in
theorem le (A : CentralizerArrangement.{u,v,w,w'} L) :
    stabilizer (rationalPoints P.D) R.Y ≤ R.r.range := by
  rw [E.range, stabilizer_eq_elementCentralizer]
  obtain ⟨S, a, ha, hi⟩ := splitCentralizer A
  have : IsAffineHom S.toGrp.X.hom := ha.1.isTorus.isConnectedReductive_of_fieldSplitting.isAffineHom
  obtain ⟨T, t, -, ht⟩ := R.regular.2
  have hY : R.Y ∈ LinearMap.range (Lie.targetMapLinear (L.l ≫ L.p) F) :=
    ⟨E.embed ((B₀.R y).X x), E.point.symm⟩
  exact toralCentralizer_le hi hY ht _

include E in
theorem comap (A : CentralizerArrangement.{u,v,w,w'} L) :
    (stabilizer (rationalPoints P.D) R.Y).comap R.r = stabilizer (B₀.R y).R ((B₀.R y).X x) := by
  have : Mono (L.l ≫ L.p).hom.hom := A.V.centralizer.1
  ext g
  rw [Subgroup.mem_comap, mem_stabilizer_iff, mem_stabilizer_iff, E.incl, E.point,
    LeviDescentActual.smul_targetMapLieHom, ← E.equivariant]
  exact (Lie.targetMapLinear_injective (L.l ≫ L.p) F).eq_iff.trans E.embed.injective.eq_iff

end LeviCoordinates
end ClassChart
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
