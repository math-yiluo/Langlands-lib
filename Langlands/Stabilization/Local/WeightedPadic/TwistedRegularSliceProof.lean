import Langlands.Stabilization.Local.WeightedPadic.TwistedSlicePassage
import Langlands.Endoscopy.GeometricTransfer.RationalJordanSupport
import Langlands.Endoscopy.Weighted.CoverMeasures
import Langlands.Endoscopy.Transfer.InvariantChartProof
import Langlands.Endoscopy.Transfer.SmallInvariantChartProof
import Langlands.Endoscopy.Transfer.FixedSliceProof
import Langlands.HarmonicAnalysis.Distribution.PrincipalCharacterProof

/-! # Twisted descent at the semisimple part -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Topology Set
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open Endoscopy.Transfer.Exponential Endoscopy.Transfer.Descent Endoscopy.GeometricTransfer
open Langlands.AlgebraicGeometry.PointTopology TraceFormula.Local AdjointDescent
open scoped Endoscopy.SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie
open scoped Endoscopy.Weighted.RationalLie Endoscopy.LieKernel.Instances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
set_option maxHeartbeats 2000000

namespace SliceTopology
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- An open embedding of the rational points of the neutral group into
the full centralizer gives right invariance for full centralizer Haar. -/
private theorem centralizer_right {M : SourceSpace F} (A : Datum F) [IsAffine A.G.X.left]
    (C : Subgroup (rationalPoints M.G)) (hC : IsClosed (C : Set (rationalPoints M.G)))
    (j : A.G ⟶ M.G) (hj : IsClosedSubgroup j)
    (le : (rationalPoints.map j).range ≤ C)
    (fin : Finite (C ⧸ (rationalPoints.map j).range.subgroupOf C))
    (db : Measure C) [db.IsHaarMeasure] : db.IsMulRightInvariant := by
  have : IsClosedImmersion j.hom.hom.left := hj
  have emb : IsClosedEmbedding (rationalPoints.map j) := isClosedEmbedding_rationalPointMap F j.hom.hom
  let φ := (rationalPoints.map j).codRestrict C (fun g => le ⟨g,rfl⟩)
  have eq : φ.range = (rationalPoints.map j).range.subgroupOf C := by
    ext x
    exact ⟨fun ⟨g,h⟩ => ⟨g, congrArg Subtype.val h⟩, fun ⟨g,h⟩ => ⟨g,Subtype.ext h⟩⟩
  have fi : Finite (C ⧸ φ.range) := by rwa [eq]
  have he : IsOpenEmbedding φ := by
    refine ⟨IsEmbedding.of_comp (emb.continuous.subtype_mk _) continuous_subtype_val emb.isEmbedding, ?_⟩
    have : φ.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    change IsOpen (φ.range : Set C)
    apply φ.range.isOpen_of_isClosed_of_finiteIndex
    rw [eq]
    exact emb.isClosed_range.preimage continuous_subtype_val
  have : LocallyCompactSpace C := hC.locallyCompactSpace
  have : SecondCountableTopology C := hC.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  exact right_invariant φ he fi (Weighted.RationalLie.haar_right A.reductive) db

private theorem make_passage [CharZero F] (fixed : FixedSliceStatement.{0})
    (small : SmallInvariantChartStatement.{0}) (chart : InvariantChartStatement.{0})
    (descent : Distribution.PrincipalCharacterStatement.{0,0,0,0})
    (M : SourceSpace F) (A : Datum F) [IsAffine A.G.X.left] {s : rationalPoints M.G}
    (m : SemisimpleModel M.α s) (j : A.G ⟶ M.G) (hj : IsClosedSubgroup j)
    (le : (rationalPoints.map j).range ≤ (rationalTwist M.α).centralizer s)
    (fin : Finite (((rationalTwist M.α).centralizer s) ⧸
      (rationalPoints.map j).range.subgroupOf ((rationalTwist M.α).centralizer s)))
    (lift : ∀ z ∈ (rationalTwist M.α).centralizer s, unipotentPoint z → z ∈ (rationalPoints.map j).range)
    (χ : ∀ g, A.χ g = M.D.ω (rationalPoints.map j g)) :
    ∃ P : Piece ((rationalTwist M.α).centralizer s) j, Nonempty (Passage M A s j P) := by
  let C := (rationalTwist M.α).centralizer s
  have hC : IsClosed (C : Set (rationalPoints M.G)) := by
    have ht : Continuous (rationalPoints.map M.α.hom) :=
      continuous_rationalPointMap F M.α.hom.hom.hom
    exact isClosed_eq ((continuous_id.inv.mul continuous_const).mul ht) continuous_const
  have : LocallyCompactSpace C := hC.locallyCompactSpace
  let db := (Measure.haar : Measure C)
  have : db.IsMulRightInvariant := centralizer_right (M := M) A C hC j hj le fin db
  have : M.D.dg.IsMulRightInvariant := Weighted.RationalLie.haar_right M.D.reductive M.D.dg
  obtain ⟨P, tr, ho, hc⟩ := good_piece fixed small M.D.reductive M.D.finiteOrder m j hj
    A.reductive (chart F A.G) le fin lift
  let a := translated M.α s
  let ρ := Homeomorph.mulRight s
  let α := BaseChange.twistedConjugationHomeomorph (rationalPoints.map M.α.hom)
  obtain ⟨_,_⟩ := LieKernel.space_t2_locallyCompact (G := A.G)
  have := disconnected_lie A.G
  have : LocallyCompactSpace P.U := P.clopen.isClosed.locallyCompactSpace
  obtain ⟨β,Q,hβ,hQ⟩ := principal C descent hC _ fin M.D.ω (locally_constant M) M.D.dg db a ρ α
    (translated_forward M.α s) (translated_centralizer M.α s) P.embedding.isEmbedding P.stable tr ho hc
  have eq (g z : rationalPoints M.G) : ρ (a.act (g,z)) = (rationalTwist M.α).conj g (z * s) :=
    restore M.α s g z
  refine ⟨P, ⟨⟨le,χ,β,Q,hβ,?_,?_⟩⟩⟩
  · have H : IsOpenMap (fun q : rationalPoints M.G × P.U => ρ (a.act (q.1, P.e q.2))) :=
      ρ.isOpenMap.comp ho
    simp only [eq] at H
    exact H
  · simp only [eq] at hQ
    exact hQ

theorem slice_of_inputs (fixed : FixedSliceStatement.{0}) (small : SmallInvariantChartStatement.{0})
    (chart : InvariantChartStatement.{0}) (descent : Distribution.PrincipalCharacterStatement.{0,0,0,0}) :
    TwistedRegularSliceStatement := by
  intro F _ _ _ _ _ M hu x _ _
  let s := jordanBase M.D.reductive M.α x
  obtain ⟨hs,u,hc,hn,he⟩ := isSemisimplePart_iff.mp (jordanBase_spec M.D.reductive M.α x)
  change u * s = x at he
  obtain ⟨Z,hZ,ha,i,hrep,hi⟩ := exists_smooth_fixedModel M.G (adjointAt M.α s).hom
  let m : SemisimpleModel M.α s :=
    { semisimple := hs, Z := Z, i := i, represents := hrep }
  let J := identityComponent m.Z
  let j := identityComponentι m.Z ≫ m.i
  obtain ⟨hj,hJ⟩ := twistedCentralizerReductive M.D.reductive M.D.finiteOrder m
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  have : Smooth J.X.hom := hJ.smooth
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  let : TopologicalSpace (rationalPoints J) := rationalPointTopology F J.X
  let A : Datum F :=
    { G := J, reductive := hJ
      χ := M.D.ω.comp (rationalPoints.map j)
      continuous := M.D.continuous.comp (continuous_rationalPointMap F j.hom.hom)
      unitary := fun g => hu.1 (rationalPoints.map j g) }
  let C := (rationalTwist M.α).centralizer s
  have : IsAffine A.G.X.left := isAffine_of_isAffineHom A.G.X.hom
  obtain ⟨-,le,⟨e⟩⟩ := schemeCentralizer M.G M.α s m.Z m.i m.represents
  have fin : Finite (C ⧸ (neutralPoints m.i).subgroupOf C) :=
    Finite.of_equiv _ (e.symm.trans (QuotientGroup.quotientRightRelEquivQuotientLeftRel _))
  obtain ⟨P,⟨D⟩⟩ := make_passage fixed small chart descent M A m j hj le fin
    (neutral_unipotent m hi) (fun _ => rfl)
  let : TopologicalSpace (Weighted.RationalLie.Space A.G) := Weighted.actualDescentLieTop (H := A.G)
  have := (LieKernel.space_t2_locallyCompact (G := A.G)).1
  refine ⟨A,(SchwartzBruhat.restrictClosed (derived_closed A)).comp D.full,D.comparison hu,?_⟩
  rw [← he]
  exact D.factor hc hn

end SliceTopology

/-- Descent at the semisimple part gives a single test map for finite regular
comparison and factorization of covariant distributions on the given orbit. -/
theorem twistedRegularSlice : TwistedRegularSliceStatement :=
  SliceTopology.slice_of_inputs fixedSlice smallInvariantChart invariantChart
    Distribution.principalCharacter

end Langlands.Stabilization.Local.WeightedPadic
