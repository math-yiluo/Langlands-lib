import Langlands.Endoscopy.Tempered.DiagramDiscriminantStatement
import Langlands.Endoscopy.LieKernel.RelativeValueUnique

/-! # The relative inner factor on exponential diagrams -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie LieTrace LieTrace.OrdinaryContext TransferFactor LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- With the same two splitting choices, the inner factor of the group
recovers the Lie algebra relative value after multiplication by `Δ_I / Δ_I'`. -/
def ChartRows.InnerComparison {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H} {y y' : Space H} {x x' : Space G}
    {d : C.Diagram y x} {d' : C.Diagram y' x'}
    {h h' : rationalPoints H} {g g' : rationalPoints G}
    (P : ChartRows.FactorPoints d h g) (P' : ChartRows.FactorPoints d' h' g')
    (c : FactorChoice d) (c' : FactorChoice d') (v : ℂ) : Prop :=
  ∃ (U : CommGroupScheme (Spec (CommRingCat.of F)))
    (left : d.choice.scTorus ⟶ U) (right : d'.choice.scTorus ⟶ U),
    IsInvariantQuotient F K d.choice.scInclusion d'.choice.scInclusion left right ∧
    (∃ w, IsDeltaIIIOneRelValue C.sc C.pinS C.pinH C.ell.toAddMonoidHom
      d.target.Z.i d.target.Z.maximal d'.target.Z.i d'.target.Z.maximal
      d.target.Y.i d'.target.Y.i d.target.a.hom d'.target.a.hom left right C.twist C.u
      (rationalCoeffEquiv F G g) (rationalCoeffEquiv F G g')
      (pointImage d.target.a.hom P.p) (pointImage d'.target.a.hom P'.p) c.sT c'.sT w) ∧
    v = (↑(c.I / c'.I * deltaIIIOneRel C.sc C.pinS C.pinH C.ell.toAddMonoidHom
      d.target.Z.i d.target.Z.maximal d'.target.Z.i d'.target.Z.maximal
      d.target.Y.i d'.target.Y.i d.target.a.hom d'.target.a.hom left right C.twist C.u
      (rationalCoeffEquiv F G g) (rationalCoeffEquiv F G g')
      (pointImage d.target.a.hom P.p) (pointImage d'.target.a.hom P'.p) c.sT c'.sT) : ℂ)

/-- In a context carrying roots and coroots compatibly, relative Lie values
can be evaluated on the group using the choice function for the relative inner factor. -/
def RelativeInnerFactorStatement : Prop :=
  RelativeValueUniqueStatement.{0} →
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H), IsConnectedReductive G → IsConnectedReductive S →
    IsConnectedReductive H → C.CarriesRoots → ∀ {y y' : Space H} {x x' : Space G}
      {d : C.Diagram y x} {d' : C.Diagram y' x'}
      {h h' : rationalPoints H} {g g' : rationalPoints G}
      (P : ChartRows.FactorPoints d h g) (P' : ChartRows.FactorPoints d' h' g') (v : ℂ),
      RelativeValue d d' v → ∃ c c', ChartRows.InnerComparison P P' c c' v

end Langlands.Endoscopy.Tempered
