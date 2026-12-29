import Langlands.Endoscopy.Tempered.OrderedCutoffStatement
import Langlands.Endoscopy.Tempered.GroupRowConjugationStatement

/-! # The three measured fibers for an ordinary endoscopic product -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace KernelRows ChartRows TraceFormula
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe i j k m

set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- One normalization of the ordinary Lie data works for all three charts.
A source hit or a pair of target hits gives all three measured fibers at
one index, and the three families rescale together. -/
def OrderedFibersStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [NormedField K] [CharZero K] [IsUltrametricDist K] [Algebra F K]
    [IsAlgClosure F K], Continuous (algebraMap F K) →
    ∀ {G S H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    {C : OrdinaryContext K G S H} {W : Type} [Group W] [TopologicalSpace W]
    (B : GroupFactors C W), IsConnectedReductive S → IsConnectedReductive H →
    C.CarriesRoots → RelativeWellDefined C →
    (∀ {y x} (a : C.Diagram y x), B.AuxiliaryOn a) →
    ∀ (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ),
    OrdinaryGeometry C D → ∀ hP : P.IsKernel, CompactNormalized P.measures →
    OrdinaryComparison K D P Q → ∀ Δ, B.Absolute Δ →
    ∃ E : OrdinaryData G H, E.rows = D.rows ∧ E.image = D.image ∧
      (∃ a : ℂ, a ≠ 0 ∧ ∀ y x, E.Δ y x = a * D.Δ y x) ∧
      OrdinaryGeometry C E ∧ OrdinaryComparison K E P Q ∧ KernelRows.Homogeneous E ∧
      OrdinaryFinite K E ∧ (ordinarySource K E).AdmitsCutoffs (ordinaryTarget K E) ∧
    ∀ (p : H ⟶ L) (q : H ⟶ R), (∀ X : Over (Spec (CommRingCat.of F)), Function.Bijective
      (fun x : X ⟶ H.X => (x ≫ p.hom.hom, x ≫ q.hom.hom))) →
    ∀ e : Space H ≃L[F] (Space L × Space R),
    (∀ x, e x = (Lie.targetMapLinear p F x, Lie.targetMapLinear q F x)) →
    IsConnectedReductive L → IsConnectedReductive R → ∀ (A : Kernel L ψ) (J : Kernel R ψ),
    CompactNormalized A.measures → CompactNormalized J.measures →
    ∃ (ha : LieTrace.Converges A) (hb : LieTrace.Converges J)
      (hX : ∀ r b, Regular G ((ordinarySource K E).point r b))
      (hY : ∀ a b, Regular L ((factorLeft K E e).point a b))
      (hZ : ∀ a b, Regular R ((factorRight K E e).point a b)),
    let X := fun a : FactorIndex K E e => rows P hP.converges (ordinarySource K E) hX a.1
    let Y := rows A ha (factorLeft K E e) hY
    let Z := rows J hb (factorRight K E e) hZ
    (∀ d r s : ℕ, (∀ x, Regular G x → orbitDim G x = d) →
      (∀ y, Regular L y → orbitDim L y = r) → (∀ z, Regular R z → orbitDim R z = s) →
      ∀ a (t : Fˣ), ∃ a', (X a).Rescales (X a') d t ∧
        (Y a).Rescales (Y a') r t ∧ (Z a).Rescales (Z a') s t) ∧
    ∀ (u : OpenPartialHomeomorph (Space G) (rationalPoints G))
      (v : OpenPartialHomeomorph (Space L) (rationalPoints L))
      (w : OpenPartialHomeomorph (Space R) (rationalPoints R)),
    0 ∈ u.source → (∀ x ∈ u.source, IsLieExponential G x (u x)) →
    0 ∈ v.source → (∀ x ∈ v.source, IsLieExponential L x (v x)) →
    0 ∈ w.source → (∀ x ∈ w.source, IsLieExponential R x (w x)) →
    ∀ {I : Type i} (T : TwistedTransferDatum.{0,i,j} (rationalPoints G) (MonoidHom.id _) I)
      (U : TwistedTransferDatum.{0,i,k} (rationalPoints L) (MonoidHom.id _) I)
      (V : TwistedTransferDatum.{0,i,m} (rationalPoints R) (MonoidHom.id _) I),
    (∀ c, ∃ h, OrderedRow C Δ p q T U V h c) →
    NearRows T U V (fun c => ∃ a,
      Fiber T u c (X a) ∧ Fiber U v c (Y a) ∧ Fiber V w c (Z a))

end Langlands.Endoscopy.Tempered
