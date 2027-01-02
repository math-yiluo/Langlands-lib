import Langlands.Endoscopy.Generic.SignedRowContraction
import Langlands.Endoscopy.Generic.StableRowContraction
import Langlands.Endoscopy.Generic.RowLocalization
import Langlands.Endoscopy.Generic.PrincipalContraction

/-! # Detection by contracting one signed transfer -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Tempered Tempered.ChartRows LieKernel MeasureTheory HarmonicAnalysis NormedSpace TraceFormula
  QuotientIntegration BaseChange HarmonicAnalysis.UnitConjugation Tempered.DirectProduct Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

universe h b r c s a o

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
/-- A single transfer of a lifted test suffices for detection given separation
at the initial scale and geometric pairing of the active classes under further
contraction. The source and target dimensions may differ. -/
def ContractedDetectionStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [NormedAlgebra F E]
    [FiniteDimensional F E] [IsUltrametricDist E] [ProperSpace E] [CharZero E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [T2Space H] [MeasurableSpace H]
    [MulAction H T] [SMulCommClass H F T] (n : ℕ),
    let G := GeneralLinear n E
    letI : MeasurableSpace G := _root_.borel G
    letI : BorelSpace G := ⟨rfl⟩
    ∀ (θ : MulAut G) (emb : H →* G) (i : T →ₗ[F] Matrix (Fin n) (Fin n) E)
      (e : OpenPartialHomeomorph T H) (U : Set T) (t : ℕ → Fˣ) (d d' rank : ℕ)
      (dG : Measure G) [dG.IsHaarMeasure] (ν : Measure H) (V : Set H) (δ : ℝ)
      (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G) (u : SchwartzBruhat G)
      {I : Type b} (D : TwistedTransferDatum.{0,b,r} G θ.toMonoidHom I) (N : I → G → Prop)
      (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F T)
      (A : T → Module.End F T) (τ : ℝ) (ε : Epsilon F) (ω : DirectProduct.WhittakerData F)
      {Q : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom Q.X.hom]
      [LocallyOfFiniteType Q.X.hom] (dg : Ambient Q) (m : Measures Q dg),
      let L := rationalPoints Q
      let Y := Space Q
      let g := fun x => emb (e x)
      let lift := tensorLift e P u
      ∀ (e' : OpenPartialHomeomorph Y L) (U' : Set Y) (W : Set L)
        {K : Type c} (p : K → L) (R : TwistedTransferDatum.{0,c,s} L (MonoidHom.id _) K)
        {J : Type a} [Fintype J] (z : I → J → K) (w : J → ℂ) (Z : I → Distribution L)
        {O : Type o} (B : RegularChart L Y O) (π : Module.End ℂ (SchwartzBruhat L))
        (M : SchwartzBruhat G → SchwartzBruhat L → Prop) (Θ : Distribution G)
        (φ : SchwartzBruhat T) (α : ℂ),
        let C := fun k y => y ∈ groupClass Q (p k)
        Continuous θ → Function.Involutive θ → Function.Injective emb → Function.Injective i →
        (∀ m, θ (emb m) = emb m) → (∀ m x, i (m • x) = (emb m).val * i x * ((emb m)⁻¹).val) →
        (∀ x ∈ e.source, (g x).val = exp (i x)) → U ⊆ e.source →
        Module.finrank F T = d + rank →
        e.target ⊆ V → TwistedFibers ν θ emb V δ P → D.IsNormalized dG →
        IsClassSystem θ.toMonoidHom N D.rep →
        CoherentMeasures Q dg m → (∀ x ∈ e'.source, IsLieExponential Q x (e' x)) →
        IsOpen U' → U' ⊆ e'.source → Module.finrank F Y = d' + rank →
        IsClassSystem (MonoidHom.id _) C R.rep → R.IsNormalized dg.val → R.factor = (fun _ _ => 1) →
        (∀ k s, let y := R.rep k s
          ∀ v (hv : Regular Q v), torus Q v = twistedCentralizer (MonoidHom.id _) y →
            (R.centralizerMeasure y).map Subtype.val = (m v hv).dh.map Subtype.val) →
        (∀ j a x, x ∈ U' → C (z j a) (e' x) → Regular Q x) →
        (∀ k b, Z k b = ∑ a, w a * ordinarySum R (z k a) b) →
        IsClopen W → (∀ y ∈ W, ∃ k : L, k * y * k⁻¹ ∈ e' '' U') →
        (∀ j, (∀ a y, C (z j a) y → y ∈ W) ∨
          ((∀ a y, C (z j a) y → y ∉ W) ∧ ∀ x ∈ U, ¬ N j (g x))) →
        Function.support φ ⊆ U → (∃ h, D.Matches Z (lift φ) h) →
        (∀ (f : SchwartzBruhat G) b, D.Matches Z f b → M f (π b)) →
        (∀ y, ∀ᶠ l in atTop, InChart e' (regularDilation d' (t l) y) (B.chart l y)) →
        (∃ᶠ l in atTop,
          let t₀ := t l
          let g' := fun x => emb (e (t₀ ^ 2 • x))
          let ρ := dilationRadius t₀
          (∀ x ∈ U, t₀ ^ 2 • x ∈ e.source) ∧ (∀ x ∈ U', t₀ ^ 2 • x ∈ e'.source) ∧
          ∀ k, ((∃ x ∈ U, N k (g' x)) ∨ (∃ a, ∃ x ∈ U', C (z k a) (e' (t₀ ^ 2 • x)))) →
            ∃ (j : I) (σ : Equiv.Perm J), (∀ a, w (σ a) = w a) ∧
              (∀ a, (∀ x ∈ U', ¬ C (z j a) (e' x) ∧ ¬ C (z k (σ a)) (e' (t₀ ^ 2 • x))) ∨
                ∃ v ∈ U', C (z j a) (e' v) ∧ C (z k (σ a)) (e' (t₀ ^ 2 • v))) ∧
              ((∀ x ∈ U, ¬ N j (g x) ∧ ¬ N k (g' x)) ∨
                ∃ v ∈ U, (i v).charpoly.Separable ∧
                  (∀ y, N j y ↔ (y * θ y).val.charpoly = (g v ^ 2).val.charpoly) ∧
                  (∀ y, N k y ↔ (y * θ y).val.charpoly = (g' v ^ 2).val.charpoly)) ∧
              (∀ x ∈ U, ∀ s s' p q,
                let y := D.rep j s
                let z := D.rep k s'
                let K := LinearMap.ker (A x)
                p⁻¹ * y * θ p = g x → q⁻¹ * z * θ q = g' x →
                (pairingSelfDualMeasure ψ (β.comp K.subtype K.subtype)).IsAddHaarMeasure ∧
                ∃ (m m' : ℝ) (R S : Pieces F), 0 < m' ∧
                  SignedCentralizerMass (D.centralizerMeasure y) emb e ψ β p (A x) m ∧
                  SignedCentralizerMass (D.centralizerMeasure z) emb e ψ β q (A x) m' ∧
                  D.factor j y = (τ : ℂ) * (m : ℂ) * R.absolute ε ω ∧
                  D.factor k z = (τ : ℂ) * (m' : ℂ) * S.absolute ε ω ∧
                  S.reduced ε ω = R.reduced ε ω ∧ S.sourceLie.root = ρ ^ d * R.sourceLie.root ∧
                  S.targetLie.root = ρ ^ d' * R.targetLie.root)) →
        Tendsto (fun l => Θ (lift (regularDilation d (t l) φ))) atTop (𝓝 α) → α ≠ 0 →
        (B.projected π).Detects M Θ

end Langlands.Endoscopy.Generic

