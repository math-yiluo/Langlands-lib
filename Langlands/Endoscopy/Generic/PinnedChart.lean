import Langlands.Endoscopy.Generic.CalibratedChart
import Langlands.Endoscopy.Tempered.ClassicalOrderedStatement
import Langlands.Endoscopy.Tempered.OrdinarySliceMassStatement
import Langlands.Endoscopy.LieTrace.OrdinaryDualGroups
import Langlands.Endoscopy.LieKernel.WeylSplit

/-! # Calibrated chart tests from a pinned regular row -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Generic
open Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie LieTrace LieTrace.OrdinaryContext LieKernel TransferFactor
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian ChartRows Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open Ngo KernelRows HarmonicAnalysis.UnitConjugation
open scoped GeometricLie
open TraceFormula MeasureTheory Langlands.Endoscopy.Classification TablePlace

universe u v w i g r o a j k m i₀ i₁ i₂ o₀ o₁ o₂ d₀ d₁ d₂

/-- Incident rational classes on a contracting square ray and the masses
of the slices in those classes. -/
def IncidentSlices {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (X : OrbitRow P.dg.val (Space G)) (u : Space G → rationalPoints G)
    {I : Type i₀} {O : Type o₀} (D : CharacterGerm.{i₀,0,o₀,d₀} I (Space G) O)
    (Y : O → Space G) (t : Fˣ) : Prop :=
  ∃ (J : O → Fin X.count) (m : Fin X.count → ℂ),
    (∀ a j, Y a ∈ closure (Set.range (fun z : ℕ × rationalPoints G =>
      (t ^ 2) ^ z.1 • (z.2⁻¹ • (X.term j).x))) ↔ j = J a) ∧
    MassSlices P X u D t J m

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxHeartbeats 450000 in
set_option maxRecDepth 16000 in
/-- A toral row with a nonempty source fibre gives the normalized chart
tests from three sets of incident slices and the pinned orbit class. -/
def PinnedChartStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p} (T₀ : F.TopologicalData),
    letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
    letI := T₀.topology
    letI := T₀.valuativeRel
    letI := T₀.localField
    ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (τ : SelfDualHaar T₀ ψ)
      {G H : GroupScheme (Spec (CommRingCat.of F.Carrier))}
      [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
      [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
      (P : Kernel G ψ) (Q : Kernel H ψ)
      {V V₁ V₂ : Type}
      [AddCommGroup V] [Module F.Carrier V] [FiniteDimensional F.Carrier V]
      [TopologicalSpace V] [IsModuleTopology F.Carrier V]
      [AddCommGroup V₁] [Module F.Carrier V₁] [FiniteDimensional F.Carrier V₁]
      [TopologicalSpace V₁] [IsModuleTopology F.Carrier V₁]
      [AddCommGroup V₂] [Module F.Carrier V₂] [FiniteDimensional F.Carrier V₂]
      [TopologicalSpace V₂] [IsModuleTopology F.Carrier V₂]
      (α : LinearMap.BilinForm F.Carrier V) (β₁ : LinearMap.BilinForm F.Carrier V₁)
      (β₂ : LinearMap.BilinForm F.Carrier V₂) (C₀ C₁ C₂ : CartanLines F.Carrier),
    ClassicalTriple α β₁ β₂ C₀ C₁ C₂ →
    ∀ (b₀ : Space G ≃ₗ[F.Carrier] V) (e₀ : Space H ≃ₗ[F.Carrier] V₁ × V₂),
    (∀ x y, P.pairing.form x y = α (b₀ x) (b₀ y)) →
    (∀ x y, Q.pairing.form x y = β₁ (e₀ x).1 (e₀ y).1 + β₂ (e₀ x).2 (e₀ y).2) →
    ∀ {W W₁ W₂ : Type}
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
      [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
      (σ : Module.End ℂ W) (σ₁ : Module.End ℂ W₁) (σ₂ : Module.End ℂ W₂),
    TorusAction C₀ σ → TorusAction C₁ σ₁ → TorusAction C₂ σ₂ →
    let ε := spectralTate T₀ ψ τ C₀.a σ /
      (spectralTate T₀ ψ τ C₁.a σ₁ * spectralTate T₀ ψ τ C₂.a σ₂)
    ∀ {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
      [Algebra F.Carrier K] [IsAlgClosure F.Carrier K], Continuous (algebraMap F.Carrier K) →
    ∀ {L R : GroupScheme (Spec (CommRingCat.of F.Carrier))}
      [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
      [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
      {C : OrdinaryContext K G G H} {Γ : Type} [Group Γ] [TopologicalSpace Γ]
      (B₀ : GroupFactors C Γ), C.HasPinnedDualGroups → (∀ g, C.twist g = g) →
    (∀ {y x} (a : C.Diagram y x), B₀.AuxiliaryOn a) →
    ∀ D : OrdinaryData G H,
    OrdinaryGeometry C D → ∀ hC : C.Compatible P P Q,
    CompactNormalized P.measures → CompactNormalized Q.measures →
    OrdinaryComparison K D P Q → OrdinaryComparison K (identityLieData K H) Q Q →
    ∀ Δ₀,
    IsWhittakerNormalized B₀.D B₀.q C.sc C.pinSC C.pinS C.pinH C.ell.toAddMonoidHom
      B₀.pair B₀.art B₀.j B₀.s₀ B₀.sH (LocalField.residueNormalizedAbsoluteValue F.Carrier)
      ε Δ₀ →
    let Δ := fun (h : rationalPoints H) (g : rationalPoints G) =>
      Δ₀ (rationalCoeffEquiv F.Carrier H h) (rationalCoeffEquiv F.Carrier G g)
    B₀.Absolute Δ →
    ∃ E : OrdinaryData G H, E.rows = D.rows ∧ E.image = D.image ∧
      OrdinaryGeometry C E ∧ OrdinaryFinite K E ∧
    ∀ (p : H ⟶ L) (q : H ⟶ R), (∀ X : Over (Spec (CommRingCat.of F.Carrier)), Function.Bijective
      (fun x : X ⟶ H.X => (x ≫ p.hom.hom, x ≫ q.hom.hom))) →
    ∀ e : Space H ≃L[F.Carrier] (Space L × Space R),
    (∀ x, e x = (Lie.targetMapLinear p F.Carrier x, Lie.targetMapLinear q F.Carrier x)) →
    IsConnectedReductive L → IsConnectedReductive R → ∀ (A : Kernel L ψ) (J : Kernel R ψ),
    CompactNormalized A.measures → CompactNormalized J.measures →
    Q.dg.val.map (fun g => (rationalPoints.map p g, rationalPoints.map q g)) =
      A.dg.val.prod J.dg.val →
    let β := prodBilinForm A.pairing.form J.pairing.form
    (∀ x y, β (e x) (e y) = Q.pairing.form x y) →
    ∃ (ha : LieTrace.Converges A) (hb : LieTrace.Converges J)
      (hX : ∀ r b, Regular G ((ordinarySource K E).point r b))
      (hY : ∀ a b, Regular L ((factorLeft K E e).point a b))
      (hZ : ∀ a b, Regular R ((factorRight K E e).point a b)),
    let X := fun a : FactorIndex K E e => rows P hC.1.converges (ordinarySource K E) hX a.1
    let Y := rows A ha (factorLeft K E e) hY
    let Z := rows J hb (factorRight K E e) hZ
    letI := t2Space_of_finiteDimensional F.Carrier (Space L)
    letI := t2Space_of_finiteDimensional F.Carrier (Space R)
    ∃ i : FactorIndex K E e, Nonempty (Fin i.1.X.n) ∧
      (∃ v : lieKernel C.pinH.torus.toGrp F.Carrier,
        i.1.y = Additive.ofMul (Lie.targetMap C.pinH.inclusion F.Carrier v)) ∧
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
    letI := secondCountableTopology_of_finiteDimensional F.Carrier (Space L)
    letI := secondCountableTopology_of_finiteDimensional F.Carrier (Space R)
    ∃ (x : Space G) (D' : C.Diagram i.1.y x) (c' : FactorChoice D'),
    D'.z = x ∧ D'.lift = 1 ∧ c'.I = 1 ∧
    ∃ Y₀ : Space C.sc.cover,
    let pin := C.pinSC.toSplitPinning
    let V' := Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F.Carrier K)).obj
      C.sc.cover) K)
    let opp := fun y : pin.base.support → V' =>
      (∀ j : pin.base.support, y j ∈ weightSpace pin.inclusion (-pin.rootDatum.root j)) ∧
      (∀ j : pin.base.support, ⁅pin.pinning.rootVector j, y j⁆ = Lie.cocharacterLieVector
        (CommGroupScheme.groupHom (pin.rootDatum.coroot j) ≫ pin.inclusion))
    (∃ y, opp y) ∧ (∀ y, opp y → Additive.ofMul
      (Lie.kernelFieldExtension (K := K) C.sc.cover Y₀.toMul) = ∑ j, y j) ∧
    let π := Lie.targetMapLinear (C.sc.covering ≫ C.sc.derivedInclusion) F.Carrier
    ∀ {I₀ : Type i₀} {I₁ : Type i₁} {I₂ : Type i₂} {O₀ : Type o₀} {O₁ : Type o₁} {O₂ : Type o₂}
      (D₁ : CharacterGerm.{i₀,0,o₀,d₀} I₀ (Space G) O₀)
      (D₂ : CharacterGerm.{i₁,0,o₁,d₁} I₁ (Space L) O₁)
      (D₃ : CharacterGerm.{i₂,0,o₂,d₂} I₂ (Space R) O₂)
      (a₀ : O₀) (t : F.Carrierˣ), orbitDim G x = D₁.dim →
    orbitDim L (e i.1.y).1 = D₂.dim → orbitDim R (e i.1.y).2 = D₃.dim →
    Tendsto (fun n : ℕ => ((t : F.Carrier) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius t‖ < 1 →
    ∀ (N₀ : O₀ → Space G) (N₁ : O₁ → Space L) (N₂ : O₂ → Space R),
    (∃ g : rationalPoints G, g • N₀ a₀ = π Y₀) →
    IncidentSlices P (X i) u D₁ N₀ t → IncidentSlices A (Y i) v D₂ N₁ t →
    IncidentSlices J (Z i) w D₃ N₂ t →
    let hs := WeylSplit.isSymm_prod A.pairing.symmetric J.pairing.symmetric
    let hn := WeylSplit.nondegenerate_prod A.pairing.symmetric J.pairing.symmetric
      A.pairing.nonsingular J.pairing.nonsingular
    CalibratedTensorTests.{g,0,0,i₀,i₁,i₂,o₀,o₁,o₂,d₀,d₁,d₂} ψ D₀.haar A.dg.val J.dg.val
      u' v w (D₀.chartMatches (factorChart D₀.positiveGroup D₀.negativeGroup c f))
      P.dx P.pairing.symmetric P.pairing.nonsingular (A.dx.prod J.dx) hs hn D₁ D₂ D₃ a₀

end Langlands.Endoscopy.Generic
