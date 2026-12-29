import Langlands.Endoscopy.Tempered.OrderedFibersStatement
import Langlands.Endoscopy.Tempered.PacketNeighborhoodsStatement

/-! # Ordered packet matching on rational exponential charts -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace KernelRows ChartRows TraceFormula Filter
open Generic Langlands.Endoscopy.Classification TablePlace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

universe u v w i g r o a j k m

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 6000 in
/-- Use the same Lie normalization for the exponential comparison, the
ordered packet equations and simultaneous rays on the three groups. -/
def OrderedNeighborhoodsStatement : Prop :=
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
      (∀ᶠ y in 𝓝 (0 : Space H), y ∈ E.rows → ∀ x, E.image y x →
        ∀ h g, IsLieExponential H y h → IsLieExponential G x g →
          Δ h g * (lieDiscriminantFactor F y : ℂ) =
            E.Δ y x * (lieDiscriminantFactor F x : ℂ)) ∧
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
    letI := t2Space_of_finiteDimensional F (Space L)
    letI := t2Space_of_finiteDimensional F (Space R)
    ∀ [MulAction (rationalPoints L × rationalPoints R) (Space L × Space R)],
    (∀ (z : rationalPoints L × rationalPoints R) (x : Space L × Space R),
      z • x = (z.1 • x.1, z.2 • x.2)) →
    A.dg.val.IsMulRightInvariant → J.dg.val.IsMulRightInvariant →
    ∃ M : FactorIndex K E e → OrbitRow (A.dg.val.prod J.dg.val) (Space L × Space R),
    (∀ a, TensorRow (Y a) (Z a) (M a)) ∧
    (∀ a, (M a).value = Distribution.tensor (Y a).value (Z a).value) ∧
    ∀ d r s : ℕ, (∀ x, Regular G x → orbitDim G x = d) →
      (∀ y, Regular L y → orbitDim L y = r) → (∀ z, Regular R z → orbitDim R z = s) →
    (∀ a (c : Fˣ) (n : ℕ), ∃ b, (X a).ray d c n = (X b).value ∧
      (Y a).ray r c n = (Y b).value ∧ (Z a).ray s c n = (Z b).value) ∧
    ∀ (u : OpenPartialHomeomorph (Space G) (rationalPoints G))
      (v : OpenPartialHomeomorph (Space L) (rationalPoints L))
      (w : OpenPartialHomeomorph (Space R) (rationalPoints R)),
    0 ∈ u.source → (∀ x ∈ u.source, IsLieExponential G x (u x)) →
    0 ∈ v.source → (∀ x ∈ v.source, IsLieExponential L x (v x)) →
    0 ∈ w.source → (∀ x ∈ w.source, IsLieExponential R x (w x)) →
    ∀ (D₀ : TablePlace.{u,v,w,i,g,r,o,a})
      (O : LocalGroup.OrderedOrbits (D₀.B.group D₀.x) D₀.positiveGroup D₀.negativeGroup)
      (b : rationalPoints G ≃ₜ* D₀.H) (c : rationalPoints L ≃ₜ* connected D₀.positiveGroup)
      (f : rationalPoints R ≃ₜ* connected D₀.negativeGroup)
      (T : TwistedTransferDatum.{0,g,j} (rationalPoints G) (MonoidHom.id _) O.Regular)
      (U : TwistedTransferDatum.{0,g,k} (rationalPoints L) (MonoidHom.id _) O.Regular)
      (V : TwistedTransferDatum.{0,g,m} (rationalPoints R) (MonoidHom.id _) O.Regular),
    T.IsNormalized P.dg.val → U.IsNormalized A.dg.val → V.IsNormalized J.dg.val →
    (∀ label, ∃ h, OrderedRow C Δ p q T U V h label) →
    ComponentRows (D₀.B.group D₀.x) b O.source T →
    ComponentRows D₀.positiveGroup c O.pos U → ComponentRows D₀.negativeGroup f O.neg V →
    (∀ φ : SchwartzBruhat (D₀.B.group D₀.x).X,
      Function.support φ ⊆ (D₀.H : Set (D₀.B.group D₀.x).X) →
      ∀ test : SchwartzBruhat (D₀.positiveGroup.X × D₀.negativeGroup.X),
      Function.support test ⊆ (D₀.orderedPair : Set (D₀.positiveGroup.X × D₀.negativeGroup.X)) →
      (D₀.pair.transfer.matching _ _ _ D₀.pair.xi φ test ↔ O.Matches φ test)) →
    OrbitalNeighborhoods X M F u (v.prod w) d (r + s) (fun φ =>
      D₀.chartMatches (factorChart D₀.positiveGroup D₀.negativeGroup c f)
        (Hecke.TestFunction.pullback b.symm.toHomeomorph φ))

end Langlands.Endoscopy.Tempered
