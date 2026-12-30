import Langlands.Endoscopy.Tempered.ClassicalRayComparisonStatement
import Langlands.Endoscopy.Tempered.KostantCoverIncidentStatement
import Langlands.Endoscopy.Tempered.IncidentChoiceStatement
import Langlands.Endoscopy.Tempered.KernelRowsStatement
import Langlands.Endoscopy.Generic.OrdinaryInvariance
import Langlands.Endoscopy.Tempered.TensorMassStatement

/-! # Ordered orbital tests with classical trace forms and stabilizer measures -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie LieTrace LieTrace.OrdinaryContext LieKernel TransferFactor
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian ChartRows Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open Ngo KernelRows HarmonicAnalysis.UnitConjugation
open scoped GeometricLie
open TraceFormula MeasureTheory Generic Langlands.Endoscopy.Classification TablePlace

universe u v w i g r o a j k m i₀ i₁ i₂ o₀ o₁ o₂ d₀ d₁ d₂

set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 450000
set_option maxRecDepth 16000

private local instance affineBaseChange {F K : Type} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

/-- The normalized coefficient on the incident ray supplies the ordered
orbital tests, with one product identity for the stabilizer measures. -/
def ClassicalOrderedStatement : Prop :=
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
    ∃ W₀ : WeilData ψ P.pairing.form Q.pairing.form,
    W₀.Kottwitz ∧ W₀.Δw = ε ∧ W₀.Δs = 1 ∧ W₀.Δopp = 1 ∧
    (W₀.εT ψ : ℂ) = spectralTate T₀ ψ τ C₀.a σ ∧
    (W₀.εT' ψ : ℂ) = spectralTate T₀ ψ τ C₁.a σ₁ * spectralTate T₀ ψ τ C₂.a σ₂ ∧
    W₀.εS = W₀.εT' ∧ W₀.Q = W₀.q ∧ W₀.Q' = W₀.q' ∧ OppositeIsotropic W₀.Q' ∧
    P.gamma / Q.gamma * ε = 1 ∧
    ∀ {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
      [Algebra F.Carrier K] [IsAlgClosure F.Carrier K], Continuous (algebraMap F.Carrier K) →
    ∀ {L R : GroupScheme (Spec (CommRingCat.of F.Carrier))}
      [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
      [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
      {C : OrdinaryContext K G G H} {Γ : Type} [Group Γ] [TopologicalSpace Γ]
      (B₀ : GroupFactors C Γ), C.CarriesRoots →
    (∀ {y x} (a : C.Diagram y x), B₀.AuxiliaryOn a) →
    ∀ D : OrdinaryData G H,
    OrdinaryGeometry C D → ∀ hC : C.Compatible P P Q,
    CompactNormalized P.measures → CompactNormalized Q.measures →
    OrdinaryComparison K D P Q → OrdinaryComparison K (identityLieData K H) Q Q →
    OrbitalBoundStatement.{0} → ∀ Δ₀,
    IsWhittakerNormalized B₀.D B₀.q C.sc C.pinSC C.pinS C.pinH C.ell.toAddMonoidHom
      B₀.pair B₀.art B₀.j B₀.s₀ B₀.sH (LocalField.residueNormalizedAbsoluteValue F.Carrier)
      ε Δ₀ →
    let Δ := fun (h : rationalPoints H) (g : rationalPoints G) =>
      Δ₀ (rationalCoeffEquiv F.Carrier H h) (rationalCoeffEquiv F.Carrier G g)
    B₀.Absolute Δ →
    ∃ E : OrdinaryData G H, E.rows = D.rows ∧ E.image = D.image ∧
      (∃ a : ℂ, a ≠ 0 ∧ ∀ y x, E.Δ y x = a * D.Δ y x) ∧
      (∀ᶠ y in 𝓝 (0 : Space H), y ∈ E.rows → ∀ x, E.image y x →
        ∀ h g, IsLieExponential H y h → IsLieExponential G x g →
          Δ h g * (lieDiscriminantFactor F.Carrier y : ℂ) =
            E.Δ y x * (lieDiscriminantFactor F.Carrier x : ℂ)) ∧
      OrdinaryGeometry C E ∧ OrdinaryComparison K E P Q ∧ KernelRows.Homogeneous E ∧
      OrdinaryFinite K E ∧ (ordinarySource K E).AdmitsCutoffs (ordinaryTarget K E) ∧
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
    Q.dx.map e = A.dx.prod J.dx ∧ P.gamma / Q.gamma = fourierTransferFactor ψ P.pairing.form β ∧
    ∃ (ha : LieTrace.Converges A) (hb : LieTrace.Converges J)
      (hX : ∀ r b, Regular G ((ordinarySource K E).point r b))
      (hY : ∀ a b, Regular L ((factorLeft K E e).point a b))
      (hZ : ∀ a b, Regular R ((factorRight K E e).point a b)),
    let X := fun a : FactorIndex K E e => rows P hC.1.converges (ordinarySource K E) hX a.1
    let Y := rows A ha (factorLeft K E e) hY
    let Z := rows J hb (factorRight K E e) hZ
    letI := t2Space_of_finiteDimensional F.Carrier (Space L)
    letI := t2Space_of_finiteDimensional F.Carrier (Space R)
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
    ∀ (i : FactorIndex K E e) (x : Space G) (D' : C.Diagram i.1.y x)
      (c' : FactorChoice D'), D'.z = x →
    let a := D'.choice
    let pin := C.pinSC
    let q₀ := pin.toSplitPinning
    let π := Lie.targetMapLinear (a.covering ≫ a.derivedInclusion) F.Carrier
    ∀ (t₀ : RootPinning q₀.inclusion q₀.rootDatum q₀.base) (coeff : q₀.base.support → ℤ),
      (∀ j, t₀.rootVector j = (coeff j : K) • q₀.pinning.rootVector j) →
      let p : SplitPinning _ := {q₀ with pinning := t₀}
      IsPrincipalExpansion p coeff → ∀ (z : RegularCartan p) (y₀ : RationalLie.Space a.cover),
        IsKostantValue p z.vector (Additive.ofMul (Lie.kernelFieldExtension (K := K)
          a.cover y₀.toMul)) → Lie.elementCentralizer G (x - π y₀).toMul = ⊤ →
        c'.I = 1 ∧ ∃ Y₀ : RationalLie.Space a.cover,
          Additive.ofMul (Lie.kernelFieldExtension (K := K) a.cover Y₀.toMul) = principalMinus p ∧
    ∀ {I₀ : Type i₀} {I₁ : Type i₁} {I₂ : Type i₂} {O₀ : Type o₀} {O₁ : Type o₁} {O₂ : Type o₂}
      (D₁ : CharacterGerm.{i₀,0,o₀,d₀} I₀ (Space G) O₀)
      (D₂ : CharacterGerm.{i₁,0,o₁,d₁} I₁ (Space L) O₁)
      (D₃ : CharacterGerm.{i₂,0,o₂,d₂} I₂ (Space R) O₂)
      (a₀ : O₀) (t : F.Carrierˣ), orbitDim G x = D₁.dim →
    orbitDim L (e i.1.y).1 = D₂.dim → orbitDim R (e i.1.y).2 = D₃.dim →
    Tendsto (fun n : ℕ => ((t : F.Carrier) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius t‖ < 1 →
    ∀ (N : O₀ → Space G) (J₀ : O₀ → Fin i.1.X.n) (m : Fin i.1.X.n → ℂ),
    (∃ g : rationalPoints G, g • π Y₀ = N a₀) →
    (∀ j, N a₀ ∈ closure (Set.range
      (fun n : ℕ × rationalPoints G => (t ^ 2) ^ n.1 • (n.2⁻¹ • i.1.X.point j))) → j = J₀ a₀) →
    (∀ j, m j ≠ 0) →
    let wt := fun j => (lieDiscriminantFactor F.Carrier (i.1.X.point j) : ℂ) * m j
    (∀ w' : Fin i.1.X.n → ℂ,
      ((X i).withWeights (fun j => wt j * w' j)).RegularSlices D₁ t (fun l => w' (J₀ l))) →
    ∀ b₁ b₂ : ℂ, m (J₀ a₀) = b₁ * b₂ →
    (Y i).RegularSlices D₂ t (fun _ => 1 / b₁) →
    (Z i).RegularSlices D₃ t (fun _ => 1 / b₂) →
    ∀ (hs : β.IsSymm) (hn : β.Nondegenerate) (d : Measure (Space L × Space R))
      [d.IsAddHaarMeasure], d = A.dx.prod J.dx →
    let Λ := fun l => E.Δ i.1.y (i.1.X.point (J₀ l)) / m (J₀ l) * m (J₀ a₀)
    (∃ g : rationalPoints G, g • i.1.X.point (J₀ a₀) = x) ∧
    Λ a₀ = E.Δ i.1.y x ∧ Λ a₀ = ε ∧
    fourierTransferFactor ψ P.pairing.form β * Λ a₀ = 1 ∧
    (∃ T' : WeilData ψ P.pairing.form β, T'.Kottwitz ∧
      Λ a₀ = normalizedNilpotentFactor T'.Δw T'.Δopp 1 ∧
      HEq T'.Q W₀.Q ∧ HEq T'.Q' W₀.Q' ∧ T'.εS = W₀.εS ∧ T'.εT = W₀.εT ∧ T'.εT' = W₀.εT') ∧
    TensorTests.{g,0,i₀,i₁,i₂,o₀,o₁,o₂,d₀,d₁,d₂,0} (F := F.Carrier) D₀.haar A.dg.val J.dg.val
      u' v w (D₀.chartMatches (factorChart D₀.positiveGroup D₀.negativeGroup c f))
      P.dx (isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular)
      d (isSelfDualBicharacter_pairingCharacter ψ hs hn) D₁ D₂ D₃ a₀ Λ

end Langlands.Endoscopy.Tempered
