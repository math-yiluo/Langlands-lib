import Langlands.Endoscopy.Tempered.OrderedCriterionStatement
import Langlands.Endoscopy.Tempered.WhittakerWeilCoefficientStatement
import Langlands.Endoscopy.LieKernel.RelativeValueUnique

/-! # Ordered tests at a Whittaker representative -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel LieTrace KernelRows ChartRows
open TraceFormula Filter MeasureTheory Generic Langlands.Endoscopy.Classification TablePlace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology
open TransferFactor LieTrace.OrdinaryContext GaloisPointComparison LocalDuality Theta
open GroupScheme.Lie GroupScheme.SplitKillingForm
open scoped GeometricLie Classical

universe u v w i g r o a j k m i₀ i₁ i₂ o₀ o₁ o₂ d₀ d₁ d₂

set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 14000

private local instance affineBaseChange {F K : Type} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- At a representative of the actual ordinary row, construct the canonical
root forms and use their Kottwitz identities and the first splitting factor
to normalize the tensor tests. The group factor fixes a single Lie datum. -/
def OrderedWhittakerStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [NormedField K] [CharZero K] [IsUltrametricDist K] [Algebra F K]
    [IsAlgClosure F K], Continuous (algebraMap F K) →
    ∀ {G H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    {C : OrdinaryContext K G G H} [IsAffineHom C.pinSC.torus.toGrp.X.hom]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] (B₀ : GroupFactors C Γ),
    C.CarriesRoots → RelativeValueUniqueStatement.{0} →
    (∀ {y x} (a : C.Diagram y x), B₀.AuxiliaryOn a) →
    ∀ (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ),
    OrdinaryGeometry C D → ∀ hC : C.Compatible P P Q,
    CompactNormalized P.measures → CompactNormalized Q.measures →
    OrdinaryComparison K D P Q → OrdinaryComparison K (identityLieData K H) Q Q →
    OrbitalHoweStatement.{0} → OrbitalBoundStatement.{0} →
    ∀ (εT εT' : UnitaryAdditiveCharacter F → ℂˣ) Δ₀,
    IsWhittakerNormalized B₀.D B₀.q C.sc C.pinSC C.pinS C.pinH C.ell.toAddMonoidHom
      B₀.pair B₀.art B₀.j B₀.s₀ B₀.sH (LocalField.residueNormalizedAbsoluteValue F)
      ((εT ψ : ℂ) / (εT' ψ : ℂ)) Δ₀ →
    let Δ := fun (h : rationalPoints H) (g : rationalPoints G) =>
      Δ₀ (rationalCoeffEquiv F H h) (rationalCoeffEquiv F G g)
    B₀.Absolute Δ →
    ∃ E : OrdinaryData G H, E.rows = D.rows ∧ E.image = D.image ∧
      (∃ a : ℂ, a ≠ 0 ∧ ∀ y x, E.Δ y x = a * D.Δ y x) ∧
      (∀ᶠ y in 𝓝 (0 : Space H), y ∈ E.rows → ∀ x, E.image y x →
        ∀ h g, IsLieExponential H y h → IsLieExponential G x g →
          Δ h g * (lieDiscriminantFactor F y : ℂ) =
            E.Δ y x * (lieDiscriminantFactor F x : ℂ)) ∧
      OrdinaryGeometry C E ∧ OrdinaryComparison K E P Q ∧ KernelRows.Homogeneous E ∧
      OrdinaryFinite K E ∧ (ordinarySource K E).AdmitsCutoffs (ordinaryTarget K E) ∧
    let A₀ := GroupScheme.baseChange (algebraBaseMap F K)
    let π := targetMapLinear (A₀.map (C.sc.covering ≫ C.sc.derivedInclusion)) K
    let d := C.pinSC
    let p₀ := d.toSplitPinning
    let e₀ := (kernelBaseChangeLinearEquiv F K G K).toLinearMap
    let B := (formExtension P.pairing.form K).compl₁₂ e₀ e₀
    ∀ Y₀ : RationalLie.Space C.sc.cover,
      let Y₁ := (kernelBaseChangeLinearEquiv F K C.sc.cover K).symm
        (GeometricLie.extend K C.sc.cover Y₀).val
      Y₁ ∈ (⨆ j : p₀.base.support, weightSpace p₀.inclusion (-p₀.rootDatum.root j)) →
      (∀ j, B (π (p₀.pinning.rootVector j)) (π Y₁) = 1) →
      ∃ s₀ : RootPinning p₀.inclusion p₀.rootDatum p₀.base,
        (∀ j : p₀.base.support, let h := corootVector p₀.inclusion (p₀.rootDatum.coroot j)
          s₀.rootVector j = (B (π h) (π h) / 2) • p₀.pinning.rootVector j) ∧
        let q₀ : GaloisPinningData F K C.sc.cover := {d with pinning := s₀}
        ∃ hq : IsRationalSplitting q₀,
          let C' : OrdinaryContext K G G H := {C with pinSC := q₀, split := ⟨C.split.1, C.split.2.1, hq⟩}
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
      (a₀ : O₀) (Λ : O₀ → ℂ) (t : Fˣ) (i : FactorIndex K E e) (ℓ : Fin i.1.X.n),
    let x := i.1.X.point ℓ
    Λ a₀ = E.Δ i.1.y x → orbitDim G x = D₁.dim →
    orbitDim L (e i.1.y).1 = D₂.dim → orbitDim R (e i.1.y).2 = D₃.dim →
    Tendsto (fun n : ℕ => ((t : F) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius t‖ < 1 →
    (X i).RegularSlices D₁ t Λ → (Y i).RegularSlices D₂ t (fun _ => 1) →
    (Z i).RegularSlices D₃ t (fun _ => 1) →
    ∀ (hs : β.IsSymm) (hn : β.Nondegenerate) (d : Measure (Space L × Space R))
      [d.IsAddHaarMeasure], d = A.dx.prod J.dx →
    ∀ (D' : C'.Diagram i.1.y x) (c' : FactorChoice D'), D'.z = x →
    let a := D'.choice
    letI : IsAffineHom a.torus.toGrp.X.hom := a.isMaximal.2.1.isAffineHom
    let i' := CommGroupScheme.groupHom D'.target.a.inv ≫ D'.target.Y.i
    let TK := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus
    let ρ := characterLattice.galoisRepresentation F K a.torus
    let R₀ := rootFinset K a.inclusion
    let RH := rootFinset K (T := a.torus) i'
    ∀ {I J₁ : Type} [Finite I] [Finite J₁]
      (L₀ : RootDatum I (splitCharacters F K a.torus) (a.lattice K))
      (L₁ : RootDatum J₁ (splitCharacters F K a.torus) (a.lattice K)),
      IsRootDatumOf (T := TK) (A₀.map a.inclusion) L₀ →
      IsRootDatumOf (T := TK) (A₀.map i') L₁ →
      IsRootSubpairing L₀ L₁ →
      (∀ j : I, c'.sT (Multiplicative.ofAdd (L₀.coroot j)) = 1 ↔ L₀.root j ∈ RH) →
      ∃ (W : Submodule F (RationalLie.Space G)) (W' : Submodule F (RationalLie.Space H))
        (M : RationalRootSpace ρ R₀ W) (N : RationalRootSpace ρ RH W')
        (Q₀ : QuadraticForm F W) (Q₁ : QuadraticForm F W'),
        IsCompl (LinearMap.range (targetMapLinear a.inclusion F)) W ∧
        IsCompl (LinearMap.range (targetMapLinear i' F)) W' ∧ M.Canonical Q₀ ∧ N.Canonical Q₁ ∧
        ∀ εS : UnitaryAdditiveCharacter F → ℂˣ,
        c'.I = 1 →
        weilIndex (fun z => ψ.complex (Q₀ z)) = (εS ψ : ℂ) / (εT ψ : ℂ) →
        weilIndex (fun z => ψ.complex (Q₁ z)) = (εS ψ : ℂ) / (εT' ψ : ℂ) →
        fourierTransferFactor ψ P.pairing.form β * Λ a₀ = 1 ∧
        (∃ T' : WeilData ψ P.pairing.form β, T'.Kottwitz ∧
          E.Δ i.1.y x = normalizedNilpotentFactor T'.Δw T'.Δopp 1 ∧
          HEq T'.Q Q₀ ∧ HEq T'.Q' Q₁ ∧ T'.εS = εS ∧ T'.εT = εT ∧ T'.εT' = εT') ∧
        TensorTests.{g,0,i₀,i₁,i₂,o₀,o₁,o₂,d₀,d₁,d₂,0} (F := F) D₀.haar A.dg.val J.dg.val
          u' v w (D₀.chartMatches (factorChart D₀.positiveGroup D₀.negativeGroup c f))
          P.dx (isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular)
          d (isSelfDualBicharacter_pairingCharacter ψ hs hn) D₁ D₂ D₃ a₀ Λ

end Langlands.Endoscopy.Tempered
