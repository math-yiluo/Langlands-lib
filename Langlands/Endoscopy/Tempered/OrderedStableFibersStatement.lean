import Langlands.Endoscopy.Tempered.StableNeighborhoodStatement
import Langlands.Endoscopy.Tempered.FactorDilationStatement

/-! # The two stable fibers of an ordered ordinary row -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace BaseChange KernelRows ChartRows TraceFormula Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

universe i j k

/-- Separation of rational classes and normalization of each centralizer
measure by its largest compact open subgroup. -/
def ChartRows.NormalizedClasses {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {I : Type i}
    (T : TwistedTransferDatum.{0,i,j} G (MonoidHom.id _) I) (c : I) : Prop :=
  (∀ b b' (v : G), v⁻¹ * T.rep c b * v = T.rep c b' → b = b') ∧
  ∀ b, ∃ t : HasLargestCompactOpenSubgroup (twistedCentralizer (MonoidHom.id _) (T.rep c b)),
    T.centralizerMeasure (T.rep c b) = t.haar

/-- A stable group row with compact normalization and the group
discriminant weight at each representative. -/
def ChartRows.StableGroupRow {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {I : Type i}
    (T : TwistedTransferDatum.{0,i,j} (rationalPoints G) (MonoidHom.id _) I)
    (g : rationalPoints G) (c : I) : Prop :=
  NormalizedClasses T c ∧
  (∀ h, h ∈ groupClass G g ↔ ∃ b, ∃ v : rationalPoints G, v⁻¹ * T.rep c b * v = h) ∧
  ∀ b, T.factor c (T.rep c b) =
    twistedDiscriminantFactor F (conjugation G (T.rep c b)).toLinearEquiv

set_option maxHeartbeats 1400000 in
/-- The ordered factors use the same ordinary index and independent
stable transversals. A common neighborhood works for every group row. -/
def OrderedStableFibersStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    (p : H ⟶ L) (q : H ⟶ R) (e : Space H ≃L[F] (Space L × Space R)),
    (∀ x, e x = (Lie.targetMapLinear p F x, Lie.targetMapLinear q F x)) →
    IsConnectedReductive H → IsConnectedReductive L → IsConnectedReductive R →
    ∀ (D : OrdinaryData G H), OrdinaryFinite K D → (∀ y ∈ D.rows, Regular H y) →
    ∀ {ψ : UnitaryAdditiveCharacter F} (A : Kernel L ψ) (B : Kernel R ψ),
    CompactNormalized A.measures → CompactNormalized B.measures →
    (∀ r : OrdinaryRow K D, Regular L (e r.y).1 ∧ Regular R (e r.y).2) ∧
    ∃ (ha : LieTrace.Converges A) (hb : LieTrace.Converges B)
      (hA : ∀ i b, Regular L ((factorLeft K D e).point i b))
      (hB : ∀ i b, Regular R ((factorRight K D e).point i b)),
      ∀ (u : OpenPartialHomeomorph (Space L) (rationalPoints L))
        (v : OpenPartialHomeomorph (Space R) (rationalPoints R)),
      0 ∈ u.source → (∀ x ∈ u.source, IsLieExponential L x (u x)) →
      0 ∈ v.source → (∀ x ∈ v.source, IsLieExponential R x (v x)) →
      ∀ᶠ y in 𝓝 (0 : Space H), y ∈ D.rows →
        ∃ i : FactorIndex K D e, i.1.y = y ∧
        ∀ h, IsLieExponential H y h →
        ∀ {I : Type i} (T : TwistedTransferDatum.{0,i,j} (rationalPoints L) (MonoidHom.id _) I)
          (U : TwistedTransferDatum.{0,i,k} (rationalPoints R) (MonoidHom.id _) I) (c : I),
        StableGroupRow T (rationalPoints.map p h) c →
        StableGroupRow U (rationalPoints.map q h) c →
        Fiber T u c (rows A ha (factorLeft K D e) hA i) ∧
        Fiber U v c (rows B hb (factorRight K D e) hB i)

end Langlands.Endoscopy.Tempered
