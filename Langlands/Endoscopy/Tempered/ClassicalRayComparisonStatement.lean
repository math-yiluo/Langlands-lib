import Langlands.Endoscopy.Tempered.WhittakerRayValueStatement
import Langlands.Endoscopy.Tempered.TorusSpectrumStatement
import Langlands.Endoscopy.Tempered.ClassicalMatrixWeilStatement

/-! # The classical Fourier factor on a Whittaker ray -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie LieTrace LieTrace.OrdinaryContext LieKernel TransferFactor
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian ChartRows Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6500 in
/-- Evaluate the Whittaker-normalized Lie factor using the original pinning
and the matrix trace pairings of Appendix D.5. The numerical Weil data are
independent of the choice of related regular elements. -/
def ClassicalRayComparisonStatement : Prop :=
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
      (B : GroupFactors A Γ), IsConnectedReductive G → IsConnectedReductive H →
    ∀ Δ, IsWhittakerNormalized B.D B.q A.sc A.pinSC A.pinS A.pinH A.ell.toAddMonoidHom
      B.pair B.art B.j B.s₀ B.sH (LocalField.residueNormalizedAbsoluteValue F.Carrier) ε Δ →
    ∀ E : OrdinaryData G H, KernelRows.Homogeneous E →
      (∀ᶠ y in 𝓝 (0 : Space H), y ∈ E.rows → ∀ x, E.image y x →
        ∀ h g, IsLieExponential H y h → IsLieExponential G x g →
          Δ (rationalCoeffEquiv F.Carrier H h) (rationalCoeffEquiv F.Carrier G g) *
            (lieDiscriminantFactor F.Carrier y : ℂ) =
              E.Δ y x * (lieDiscriminantFactor F.Carrier x : ℂ)) →
    ∀ {y x} (d : A.Diagram y x) (c : FactorChoice d), d.z = x →
    B.AuxiliaryOn d → y ∈ E.rows → E.image y x →
    E.Δ y x = normalizedNilpotentFactor D.Δw D.Δopp (c.I : ℂ) ∧
    P.gamma / Q.gamma * E.Δ y x = (c.I : ℂ) ∧
    (c.I = 1 → E.Δ y x = normalizedNilpotentFactor D.Δw D.Δopp 1 ∧
      P.gamma / Q.gamma * E.Δ y x = 1)

end Langlands.Endoscopy.Tempered
