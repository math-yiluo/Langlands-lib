import Langlands.Endoscopy.Generic.SignedNormChart
import Langlands.Endoscopy.Generic.SignedRayClasses
import Langlands.Endoscopy.Generic.SignedRescaling
import Langlands.Endoscopy.Generic.SignedRayRows
import Langlands.Endoscopy.Tempered.GeometricProductTransferStatement

/-! # Signed orbital rows for a geometric norm and an absolute formula -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis NormedSpace MulAction TraceFormula Filter
  QuotientIntegration QuasiSplitUnitary BaseChange Weighted HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology Classical NNReal
open Tempered.DirectProduct
open scoped _root_.CategoryTheory.MonObj
universe h r v u

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

set_option maxHeartbeats 4500000 in
/-- A common normalization of the source centralizers works for every
contracting ray whose fixed exponentials present the geometric pieces. -/
def SignedGeometricRowsStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [NormedAlgebra F E]
    [FiniteDimensional F E] [IsUltrametricDist E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [MulAction H T] [ContinuousSMul H T]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (jH : H →* GeneralLinear (n+1) E)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (e : OpenPartialHomeomorph T H)
    (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F T) (d : T → T →ₗ[F] T) (z : T),
    Topology.IsEmbedding jH → (∀ g, glTwist σ (n+1) hσ g = g ↔ ∃ j, jH j = g) →
    Topology.IsEmbedding i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
    (∀ j v, i (j • v) = (jH j).val * i v * ((jH j)⁻¹).val) →
    0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (jH (e y)).val = exp (i y)) →
    β.Nondegenerate → (∀ y z, β y z = signedTraceForm F E (n+1) (i y) (i z)) →
    (∀ y w, i (d y w) = i y * i w - i w * i y) → i z = oppositeUnitShift (n+1) E →
    let G := GeneralLinear (n+1) E
    let θ := glTwist σ (n+1) hσ
    let X := signedMovingUpper σ (n+1)
    let Y := signedMovingLower σ (n+1)
    let a := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ)
    let δ := a ^ Module.finrank F (X × Y)
    let τ := a ^ (Module.finrank F Y - Module.finrank F X)
    let Δ₁ := fun x => (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (detModuloKernel (d x))) : ℂ)
    let rank := Module.finrank F (d z).ker
    let d₀ := Module.finrank F (T ⧸ (d z).ker)
    letI : MeasurableSpace G := _root_.borel G
    letI : BorelSpace G := ⟨rfl⟩
    ∀ (dg : Measure G) [dg.IsHaarMeasure] [dg.Regular] (V : Set H)
      (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
      (u : SchwartzBruhat G),
      e.target ⊆ V → TwistedFibers ν θ jH V δ P → Distribution.ofMeasure dg u = 1 →
      ∀ (Λ : Geometry F) (ρ : G ≃* Λ.source), SignedNormCoordinates σ (n+1) Λ.θ ρ →
      let N := fun idx₀ : Λ.index => fun y : G => Λ.Matches idx₀.val (ρ y)
      ∀ (D : TwistedTransferDatum.{0,0,r} G θ.toMonoidHom Λ.index),
        D.IsNormalized dg → IsClassSystem θ.toMonoidHom N D.rep →
        ∃ a : G → ℝ≥0, (∀ y, 0 < a y) ∧
          let D₀ := rescaleTwisted D a
          D₀.IsNormalized dg ∧
          (∀ {Z : Type u} [AddCommGroup Z] [Module ℂ Z] (SO : Λ.index → Z →ₗ[ℂ] ℂ)
            (f : G → ℂ) (h : Z), D₀.Matches SO f h ↔ D.Matches SO f h) ∧
          ∀ (Φ : Formula Λ) (ε : DirectProduct.Epsilon F),
            let Δ := fun idx₀ : Λ.index => fun y : G => Φ.delta ε idx₀.val (ρ y)
            let D' := { D₀ with factor := Δ }
            D'.IsNormalized dg ∧
            ((∀ idx₀ y p, N idx₀ y → Δ idx₀ (p⁻¹ * y * θ p) = Δ idx₀ y) →
            ∀ (idx₀ : ℕ → Λ.index) (t : ℕ → Fˣ) (v : T) (b : Λ.index → ℂ),
              Tendsto (fun l => (t l : F)) atTop (𝓝 0) → (i v).charpoly.Separable →
              let g := fun l x => jH (e (t l ^ 2 • x))
              (∀ᶠ l in atTop, N (idx₀ l) (g l v)) →
              ∀ B : OrbitRow ν T,
                (∀ j k, (B.term j).x ∈ orbit H (B.term k).x → j = k) →
                (∀ y, (∃ q : G, i y = q.val * i v * (q⁻¹).val) ↔
                  ∃ j, y ∈ orbit H (B.term j).x) →
                (∀ j, (B.term j).SelfDualMass ψ β e (d (B.term j).x) 1) →
                ∀ Q : Fin B.count → FactorRay.{0,v} F,
                  (∀ᶠ l in atTop, ∀ j, let x := g l (B.term j).x
                    ∀ hm : N (idx₀ l) x,
                      let R := Φ.terms (idx₀ l).val (ρ x) (idx₀ l).property hm
                      FullTorusMatrix (signedTangentAction σ hσ x) R.sourceLie ∧
                      R.targetLie.root = b (idx₀ l) ∧ (Q j).Presents R (t l)) →
                  (∀ᶠ l in atTop, ∃ (idx : Fin B.count ↪ D'.Rep (idx₀ l))
                    (p : Fin B.count → G), ∀ j, let y := D'.rep (idx₀ l) (idx j)
                      (p j)⁻¹ * y * θ (p j) = g l (B.term j).x ∧
                      ∀ m, SignedCentralizerMass (D'.centralizerMeasure y) jH e ψ β (p j)
                        (d (B.term j).x) m ↔ m = τ⁻¹) ∧
                  ∃ h : ∀ j, (Q j).Regular,
                    let w := fun j => ((Q j).leading (h j) : ℂ)
                    let B' := B.withWeights (fun j => w j * Δ₁ (B.term j).x)
                    let s := (ε.value Φ.action.character : ℂ) *
                      ((Real.sqrt τ / Real.sqrt δ : ℝ) : ℂ)
                    (∀ j, (Q j).Unitary → ‖w j‖ = 1) ∧
                    ∀ φ, ∀ᶠ l in atTop,
                      s * ((dilationRadius (t l) ^ 2) ^ rank)⁻¹ * B'.value φ =
                        b (idx₀ l) * ∑ k, D'.factor (idx₀ l) (D'.rep (idx₀ l) k) *
                          twistedOrbitalIntegral θ.toMonoidHom (D'.rep (idx₀ l) k)
                            (D'.quotientMeasure (D'.rep (idx₀ l) k))
                            (tensorLift e P u (regularDilation d₀ (t l) φ)))

end Langlands.Endoscopy.Generic
