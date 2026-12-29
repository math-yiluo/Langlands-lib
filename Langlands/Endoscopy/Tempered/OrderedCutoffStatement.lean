import Langlands.Endoscopy.Tempered.MatchingCutoffStatement
import Langlands.Endoscopy.Tempered.OrdinarySourceChartStatement
import Langlands.Endoscopy.Tempered.OrderedStableFibersStatement

/-! # Small logarithms for ordered transfer rows -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace KernelRows ChartRows TraceFormula Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

universe g l r i j k m

/-- A condition on labels whenever a source orbit or a pair of target
orbits meets the respective identity neighborhood. -/
def ChartRows.NearRows {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {L : Type l} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [MeasurableSpace L] [BorelSpace L] {R : Type r} [Group R]
    [TopologicalSpace R] [IsTopologicalGroup R] [MeasurableSpace R] [BorelSpace R]
    {I : Type i} (T : TwistedTransferDatum.{g,i,j} G (MonoidHom.id G) I)
    (U : TwistedTransferDatum.{l,i,k} L (MonoidHom.id L) I)
    (V : TwistedTransferDatum.{r,i,m} R (MonoidHom.id R) I) (P : I → Prop) : Prop :=
  ∃ A ∈ 𝓝 (1 : G), ∃ B ∈ 𝓝 (1 : L × R), ∀ c,
    ((∃ b, ∃ g : G, g⁻¹ * T.rep c b * g ∈ A) ∨
      (∃ b b', ∃ u : L, ∃ v : R, (u⁻¹ * U.rep c b * u, v⁻¹ * V.rep c b' * v) ∈ B)) → P c

/-- One ordinary group row together with its stable rows in the two
factors, using compact normalization for all three transversals. -/
def ChartRows.OrderedRow {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]
    {G S H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    (C : OrdinaryContext K G S H) (Δ : rationalPoints H → rationalPoints G → ℂ)
    (p : H ⟶ L) (q : H ⟶ R) {I : Type i}
    (T : TwistedTransferDatum.{0,i,j} (rationalPoints G) (MonoidHom.id _) I)
    (U : TwistedTransferDatum.{0,i,k} (rationalPoints L) (MonoidHom.id _) I)
    (V : TwistedTransferDatum.{0,i,m} (rationalPoints R) (MonoidHom.id _) I)
    (h : rationalPoints H) (c : I) : Prop :=
  QuasiSplitRow C h ∧ GroupRow C Δ T h c ∧ NormalizedClasses T c ∧
    StableGroupRow U (rationalPoints.map p h) c ∧ StableGroupRow V (rationalPoints.map q h) c

/-- Small supports on the source and on the ordered pair of target groups
suffice to find a small conjugate of an endoscopic logarithm. -/
def OrderedCutoffStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    (p : H ⟶ L) (q : H ⟶ R), (∀ X : Over (Spec (CommRingCat.of F)), Function.Bijective
      (fun x : X ⟶ H.X => (x ≫ p.hom.hom, x ≫ q.hom.hom))) →
    ∀ (C : OrdinaryContext K G S H), IsConnectedReductive G → IsConnectedReductive S →
    IsConnectedReductive H → ∀ D : OrdinaryData G H, OrdinaryGeometry C D → OrdinaryFinite K D →
    (ordinarySource K D).AdmitsCutoffs (ordinaryTarget K D) → KernelRows.Homogeneous D →
    ∀ W ∈ 𝓝 (0 : Space H), ∀ {I : Type i}
    (T : TwistedTransferDatum.{0,i,j} (rationalPoints G) (MonoidHom.id _) I)
    (U : TwistedTransferDatum.{0,i,k} (rationalPoints L) (MonoidHom.id _) I)
    (V : TwistedTransferDatum.{0,i,m} (rationalPoints R) (MonoidHom.id _) I),
    NearRows T U V (fun c => ∀ Δ h, OrderedRow C Δ p q T U V h c → LogNear H W h)

end Langlands.Endoscopy.Tempered
