import Langlands.Endoscopy.Tempered.CompactMeasuresStatement
import Langlands.Endoscopy.Tempered.FrameMassStatement
import Langlands.Endoscopy.LieTrace.OrdinaryGeometry
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPiStatement

/-! # Centralizer masses for ordinary endoscopy with a product target -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel LieTrace KernelRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option maxHeartbeats 1800000 in
/-- At any related pair the ratio of compact-normalized group Haar to the
self-dual Cartan measure factors over arbitrary rational representatives
of the two projected stable classes. -/
def OrdinaryCartanMassStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {G H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    {ψ : UnitaryAdditiveCharacter F} {C : OrdinaryContext K G G H}
    (P : Kernel G ψ) (Q : Kernel H ψ) (A : Kernel L ψ) (B : Kernel R ψ)
    (hc : C.Compatible P P Q) (ha : LieTrace.Converges A) (hb : LieTrace.Converges B),
    IsConnectedReductive L → IsConnectedReductive R →
    CompactNormalized P.measures → CompactNormalized Q.measures →
    CompactNormalized A.measures → CompactNormalized B.measures →
    ∀ (p : H ⟶ L) (q : H ⟶ R), (∀ X : Over (Spec (CommRingCat.of F)), Function.Bijective
      (fun x : X ⟶ H.X => (x ≫ p.hom.hom, x ≫ q.hom.hom))) →
    ∀ e : Space H ≃L[F] (Space L × Space R),
    (∀ x, e x = (Lie.targetMapLinear p F x, Lie.targetMapLinear q F x)) →
    Q.dg.val.map (fun g => (rationalPoints.map p g, rationalPoints.map q g)) =
      A.dg.val.prod B.dg.val →
    (∀ x y, prodBilinForm A.pairing.form B.pairing.form (e x) (e y) = Q.pairing.form x y) →
    ∀ (y : Space H) (x : Space G) (l : Space L) (r : Space R), C.Diagram y x →
    l ∈ stable L K (e y).1 → r ∈ stable R K (e y).2 →
    ∀ (hx : Regular G x) (hl : Regular L l) (hr : Regular R r)
      (u : OpenPartialHomeomorph (Space G) (rationalPoints G))
      (v : OpenPartialHomeomorph (Space L) (rationalPoints L))
      (w : OpenPartialHomeomorph (Space R) (rationalPoints R)),
    0 ∈ u.source → (∀ z ∈ u.source, IsLieExponential G z (u z)) →
    0 ∈ v.source → (∀ z ∈ v.source, IsLieExponential L z (v z)) →
    0 ∈ w.source → (∀ z ∈ w.source, IsLieExponential R z (w z)) →
    ∀ a a₁ a₂ m b₁ b₂ : ℂ,
    (term P hc.1.converges x hx a).FrameMass u (Cartan G x).subtype (P.dZ x) m →
    (term A ha l hl a₁).FrameMass v (Cartan L l).subtype (A.dZ l) b₁ →
    (term B hb r hr a₂).FrameMass w (Cartan R r).subtype (B.dZ r) b₂ →
    m = b₁ * b₂

end Langlands.Endoscopy.Tempered
