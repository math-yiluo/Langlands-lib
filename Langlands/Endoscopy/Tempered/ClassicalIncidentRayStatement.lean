import Langlands.Endoscopy.Tempered.ClassicalRayComparisonStatement
import Langlands.Endoscopy.Tempered.KostantCoverIncidentStatement
import Langlands.Endoscopy.Tempered.IncidentChoiceStatement
import Langlands.Endoscopy.Tempered.KernelRowsStatement
import Langlands.Endoscopy.Generic.OrdinaryInvariance

/-! # Normalized transfer at the incident regular coefficient -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie LieTrace LieTrace.OrdinaryContext LieKernel TransferFactor
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian ChartRows Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open Ngo KernelRows HarmonicAnalysis.UnitConjugation
open scoped GeometricLie

universe i o k

private local instance affineBaseChange {F K : Type} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxRecDepth 13000 in
/-- Evaluate the ordinary row selected by the limiting nilpotent orbit.
Only the stabilizer mass at this one index enters the normalizing constant. -/
def ClassicalIncidentRayStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p} (T : F.TopologicalData),
    letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (τ : SelfDualHaar T ψ)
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
      (β : LinearMap.BilinForm F.Carrier V) (β₁ : LinearMap.BilinForm F.Carrier V₁)
      (β₂ : LinearMap.BilinForm F.Carrier V₂) (C C₁ C₂ : CartanLines F.Carrier),
    ClassicalTriple β β₁ β₂ C C₁ C₂ →
    ∀ (b : Space G ≃ₗ[F.Carrier] V) (e : Space H ≃ₗ[F.Carrier] V₁ × V₂),
    (∀ x y, P.pairing.form x y = β (b x) (b y)) →
    (∀ x y, Q.pairing.form x y = β₁ (e x).1 (e y).1 + β₂ (e x).2 (e y).2) →
    ∀ {W W₁ W₂ : Type}
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
      [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
      (σ : Module.End ℂ W) (σ₁ : Module.End ℂ W₁) (σ₂ : Module.End ℂ W₂),
    TorusAction C σ → TorusAction C₁ σ₁ → TorusAction C₂ σ₂ →
    let ε := spectralTate T ψ τ C.a σ /
      (spectralTate T ψ τ C₁.a σ₁ * spectralTate T ψ τ C₂.a σ₂)
    ∃ D : WeilData ψ P.pairing.form Q.pairing.form,
    D.Kottwitz ∧ D.Δw = ε ∧ D.Δs = 1 ∧ D.Δopp = 1 ∧
    (D.εT ψ : ℂ) = spectralTate T ψ τ C.a σ ∧
    (D.εT' ψ : ℂ) = spectralTate T ψ τ C₁.a σ₁ * spectralTate T ψ τ C₂.a σ₂ ∧
    D.εS = D.εT' ∧ D.Q = D.q ∧ D.Q' = D.q' ∧ OppositeIsotropic D.Q' ∧
    P.gamma / Q.gamma * ε = 1 ∧
    ∀ {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
      [Algebra F.Carrier K] [IsAlgClosure F.Carrier K], Continuous (algebraMap F.Carrier K) →
    ∀ {A : OrdinaryContext K G G H} {Γ : Type} [Group Γ] [TopologicalSpace Γ]
      (B : GroupFactors A Γ), ∀ hP : P.IsKernel, IsConnectedReductive H →
    ∀ Δ, IsWhittakerNormalized B.D B.q A.sc A.pinSC A.pinS A.pinH A.ell.toAddMonoidHom
      B.pair B.art B.j B.s₀ B.sH (LocalField.residueNormalizedAbsoluteValue F.Carrier) ε Δ →
    ∀ E : OrdinaryData G H, OrdinaryGeometry A E → OrdinaryComparison K E P Q →
    KernelRows.Homogeneous E →
      (∀ᶠ y in 𝓝 (0 : Space H), y ∈ E.rows → ∀ x, E.image y x →
        ∀ h g, IsLieExponential H y h → IsLieExponential G x g →
          Δ (rationalCoeffEquiv F.Carrier H h) (rationalCoeffEquiv F.Carrier G g) *
            (lieDiscriminantFactor F.Carrier y : ℂ) =
              E.Δ y x * (lieDiscriminantFactor F.Carrier x : ℂ)) →
    ∀ (r : OrdinaryRow K E) {x : Space G} (D₀ : A.Diagram r.y x) (b₀ : FactorChoice D₀),
    D₀.z = x → B.AuxiliaryOn D₀ → E.image r.y x →
    let a := D₀.choice
    let d := A.pinSC
    let q := d.toSplitPinning
    let f := Lie.targetMapLinear (a.covering ≫ a.derivedInclusion) F.Carrier
    ∀ (t : RootPinning q.inclusion q.rootDatum q.base) (c : q.base.support → ℤ),
      (∀ j, t.rootVector j = (c j : K) • q.pinning.rootVector j) →
      let p : SplitPinning _ := {q with pinning := t}
      IsPrincipalExpansion p c → ∀ (z : RegularCartan p) (Y : RationalLie.Space a.cover),
        IsKostantValue p z.vector (Additive.ofMul (Lie.kernelFieldExtension (K := K)
          a.cover Y.toMul)) → Lie.elementCentralizer G (x - f Y).toMul = ⊤ →
        b₀.I = 1 ∧ ∃ Y₀ : RationalLie.Space a.cover,
          Additive.ofMul (Lie.kernelFieldExtension (K := K) a.cover Y₀.toMul) = principalMinus p ∧
          ∀ (s : F.Carrierˣ), Tendsto (fun n : ℕ => ((s : F.Carrier) ^ 2) ^ n) atTop (𝓝 0) →
          ∀ (hX : ∀ r' j, Regular G ((ordinarySource K E).point r' j))
            {I : Type i} {O : Type o} (U : CharacterGerm.{i,0,o,k} I (Space G) O)
            (a₀ : O) (N : O → Space G) (J : O → Fin r.X.n) (m : Fin r.X.n → ℂ),
          (∃ g : rationalPoints G, g • f Y₀ = N a₀) →
          (∀ j, N a₀ ∈ closure (Set.range
            (fun p : ℕ × rationalPoints G => (s ^ 2) ^ p.1 • (p.2⁻¹ • r.X.point j))) → j = J a₀) →
          (∀ j, m j ≠ 0) →
          let X := rows P hP.converges (ordinarySource K E) hX r
          let u := fun j => (lieDiscriminantFactor F.Carrier (r.X.point j) : ℂ) * m j
          (∀ v : Fin r.X.n → ℂ,
            (X.withWeights (fun j => u j * v j)).RegularSlices U s (fun l => v (J l))) →
          let Λ := fun l => E.Δ r.y (r.X.point (J l)) / m (J l) * m (J a₀)
          (∃ g : rationalPoints G, g • r.X.point (J a₀) = x) ∧
          X.RegularSlices U s (fun l => Λ l / m (J a₀)) ∧
          Λ a₀ = E.Δ r.y x ∧ Λ a₀ = ε ∧
          Λ a₀ = normalizedNilpotentFactor D.Δw D.Δopp 1 ∧
          P.gamma / Q.gamma * Λ a₀ = 1

end Langlands.Endoscopy.Tempered
