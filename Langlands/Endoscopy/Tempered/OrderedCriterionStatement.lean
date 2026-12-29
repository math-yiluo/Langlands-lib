import Langlands.Endoscopy.Tempered.OrderedNeighborhoodsStatement
import Langlands.Endoscopy.Generic.StableKernel
import Langlands.Endoscopy.LieTrace.OrbitalHowe
import Langlands.Endoscopy.LieKernel.OrbitalBound
import Langlands.Endoscopy.Tempered.RowTransportStatement
import Langlands.Endoscopy.Tempered.SelectedTensorStatement

/-! # Simultaneous test rows in ordered packet coordinates -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel LieTrace KernelRows ChartRows
open TraceFormula Filter MeasureTheory Generic Langlands.Endoscopy.Classification TablePlace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

universe u v w i g r o a j k m h i₀ i₁ i₂ o₀ o₁ o₂ d₀ d₁ d₂ z

/-- The orbital conditions of `TablePlace.TensorRows`, with the actions,
charts and germs specified separately so that they can come from Lie algebras. -/
def TensorTests {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (dg : Measure G)
    {H L : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (ν : Measure H)
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] (ρ : Measure L)
    {Y Z N : Type}
    [AddCommGroup Y] [Module F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
    [MeasurableSpace Y] [MulAction G Y]
    [AddCommGroup Z] [Module F Z] [TopologicalSpace Z] [IsModuleTopology F Z]
    [MeasurableSpace Z] [T2Space Z] [MulAction H Z]
    [AddCommGroup N] [Module F N] [TopologicalSpace N] [IsModuleTopology F N]
    [MeasurableSpace N] [T2Space N] [MulAction L N] [MulAction (H × L) (Z × N)]
    (u : OpenPartialHomeomorph Y G) (v : OpenPartialHomeomorph Z H)
    (w : OpenPartialHomeomorph N L) (matchTest : SchwartzBruhat G → SchwartzBruhat (H × L) → Prop)
    (dY : Measure Y) {e : Y → Y → ℂ} (he : IsSelfDualBicharacter e)
    (dZ : Measure (Z × N)) {e' : Z × N → Z × N → ℂ} (he' : IsSelfDualBicharacter e')
    {I : Type i₀} {J : Type i₁} {K : Type i₂} {O : Type o₀} {P : Type o₁} {Q : Type o₂}
    (A : CharacterGerm.{i₀,0,o₀,d₀} I Y O) (B : CharacterGerm.{i₁,0,o₁,d₁} J Z P)
    (C : CharacterGerm.{i₂,0,o₂,d₂} K N Q) (a₀ : O) (Δ : O → ℂ) : Prop :=
  letI := IsModuleTopology.isTopologicalAddGroup F Y
  letI := IsModuleTopology.isTopologicalAddGroup F (Z × N)
  ∃ (R : Type z) (X : R → OrbitRow dg Y) (S : R → OrbitRow ν Z)
    (T : R → OrbitRow ρ N) (M : R → OrbitRow (ν.prod ρ) (Z × N))
    (r₁ r₂ : ℕ) (q₀ : R) (c : Fˣ),
    (∀ i, TensorRow (S i) (T i) (M i)) ∧ CosetVolumes X M ∧
    CosetIntegrals X M dY he dZ he' (Δ a₀)⁻¹ ∧
    Module.finrank F Y = A.dim + (r₁ + r₂) ∧
    Module.finrank F Z = B.dim + r₁ ∧ Module.finrank F N = C.dim + r₂ ∧
    OrbitalNeighborhoods X M F u (v.prod w) A.dim (B.dim + C.dim) matchTest ∧
    Tendsto (fun m : ℕ => ((c : F) ^ 2) ^ m) atTop (𝓝 0) ∧ ‖dilationRadius c‖ < 1 ∧
    (∀ᶠ m in atTop, ∃ i z w, (X q₀).ray A.dim c m = (z * w : ℂ) • (X i).value ∧
      (S q₀).ray B.dim c m = z • (S i).value ∧ (T q₀).ray C.dim c m = w • (T i).value) ∧
    (X q₀).RegularSlices A c Δ ∧ (S q₀).RegularSlices B c (fun _ => 1) ∧
    (T q₀).RegularSlices C c (fun _ => 1)

set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxRecDepth 6500 in
/-- One normalization for the finite tests, group matching and regular
slices, with the quotient of Weil indices evaluated in product coordinates. -/
def OrderedCriterionStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [NormedField K] [CharZero K] [IsUltrametricDist K] [Algebra F K]
    [IsAlgClosure F K], Continuous (algebraMap F K) →
    ∀ {G S H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    {C : OrdinaryContext K G S H} {W : Type} [Group W] [TopologicalSpace W]
    (B : GroupFactors C W), C.CarriesRoots → RelativeWellDefined C →
    (∀ {y x} (a : C.Diagram y x), B.AuxiliaryOn a) →
    ∀ (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F}
      (P : Kernel G ψ) (N : Kernel S ψ) (Q : Kernel H ψ),
    OrdinaryGeometry C D → ∀ hC : C.Compatible P N Q,
    CompactNormalized P.measures → CompactNormalized Q.measures →
    OrdinaryComparison K D P Q → OrdinaryComparison K (identityLieData K H) Q Q →
    OrbitalHoweStatement.{0} → OrbitalBoundStatement.{0} → ∀ Δ, B.Absolute Δ →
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
    Q.dg.val.map (fun g => (rationalPoints.map p g, rationalPoints.map q g)) =
      A.dg.val.prod J.dg.val →
    let β := prodBilinForm A.pairing.form J.pairing.form
    (∀ x y, β (e x) (e y) = Q.pairing.form x y) →
    Q.dx.map e = A.dx.prod J.dx ∧ P.gamma / Q.gamma = fourierTransferFactor ψ P.pairing.form β ∧
    ∃ (ha : LieTrace.Converges A) (hb : LieTrace.Converges J)
      (hX : ∀ r b, Regular G ((ordinarySource K E).point r b))
      (hY : ∀ a b, Regular L ((factorLeft K E e).point a b))
      (hZ : ∀ a b, Regular R ((factorRight K E e).point a b)),
    let X := fun a : FactorIndex K E e => rows P hC.1.converges (ordinarySource K E) hX a.1
    let Y := rows A ha (factorLeft K E e) hY
    let Z := rows J hb (factorRight K E e) hZ
    letI := t2Space_of_finiteDimensional F (Space L)
    letI := t2Space_of_finiteDimensional F (Space R)
    ∀ [MulAction (rationalPoints L × rationalPoints R) (Space L × Space R)],
    (∀ (z : rationalPoints L × rationalPoints R) (x : Space L × Space R),
      z • x = (z.1 • x.1, z.2 • x.2)) →
    A.dg.val.IsMulRightInvariant → J.dg.val.IsMulRightInvariant →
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
    ∀ [MulAction D₀.H (Space G)] (u' : OpenPartialHomeomorph (Space G) D₀.H),
    P.dg.val.map b = D₀.haar → (∀ (g : rationalPoints G) (x : Space G), b g • x = g • x) →
    u.source = u'.source → (∀ x ∈ u.source, u' x = b (u x)) →
    letI := secondCountableTopology_of_finiteDimensional F (Space L)
    letI := secondCountableTopology_of_finiteDimensional F (Space R)
    ∀ {I₀ : Type i₀} {I₁ : Type i₁} {I₂ : Type i₂} {O₀ : Type o₀} {O₁ : Type o₁} {O₂ : Type o₂}
      (D₁ : CharacterGerm.{i₀,0,o₀,d₀} I₀ (Space G) O₀)
      (D₂ : CharacterGerm.{i₁,0,o₁,d₁} I₁ (Space L) O₁)
      (D₃ : CharacterGerm.{i₂,0,o₂,d₂} I₂ (Space R) O₂)
      (a₀ : O₀) (Λ : O₀ → ℂ) (t : Fˣ) (i : FactorIndex K E e) (x : Space G),
    E.image i.1.y x → orbitDim G x = D₁.dim →
    orbitDim L (e i.1.y).1 = D₂.dim → orbitDim R (e i.1.y).2 = D₃.dim →
    Tendsto (fun n : ℕ => ((t : F) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius t‖ < 1 →
    (X i).RegularSlices D₁ t Λ → (Y i).RegularSlices D₂ t (fun _ => 1) →
    (Z i).RegularSlices D₃ t (fun _ => 1) →
    ∀ (hs : β.IsSymm) (hn : β.Nondegenerate) (d : Measure (Space L × Space R))
      [d.IsAddHaarMeasure], d = A.dx.prod J.dx →
    ∀ T : WeilData ψ P.pairing.form Q.pairing.form,
    T.Kottwitz → Λ a₀ = normalizedNilpotentFactor T.Δw T.Δopp 1 →
    fourierTransferFactor ψ P.pairing.form β * Λ a₀ = 1 ∧
    (∃ T' : WeilData ψ P.pairing.form β, T'.Kottwitz ∧
      Λ a₀ = normalizedNilpotentFactor T'.Δw T'.Δopp 1 ∧
      HEq T'.Q T.Q ∧ HEq T'.Q' T.Q' ∧ T'.εS = T.εS ∧ T'.εT = T.εT ∧ T'.εT' = T.εT') ∧
    TensorTests.{g,0,i₀,i₁,i₂,o₀,o₁,o₂,d₀,d₁,d₂,0} (F := F) D₀.haar A.dg.val J.dg.val
      u' v w (D₀.chartMatches (factorChart D₀.positiveGroup D₀.negativeGroup c f))
      P.dx (isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular)
      d (isSelfDualBicharacter_pairingCharacter ψ hs hn) D₁ D₂ D₃ a₀ Λ

end Langlands.Endoscopy.Tempered
