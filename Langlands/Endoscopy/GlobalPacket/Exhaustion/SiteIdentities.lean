import Langlands.Endoscopy.GlobalPacket.Exhaustion.CompanionSupport
import Langlands.Endoscopy.GlobalPacket.Exhaustion.TwistedOmission
import Langlands.Endoscopy.GlobalPacket.Exhaustion.DiscreteRange

/-! # Choosing the comparison at each parameter of one family -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8200
set_option maxHeartbeats 13500000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL Langlands.Endoscopy.Data
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral Langlands.Stabilization.Spectral.AdelicTwist.Stability

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Langlands.Stabilization.Spectral.Theorem
open Langlands.Stabilization
open Langlands.Automorphic Langlands.Endoscopy.Classification Packet
universe r u v w k m v₀ w₀ b₀ a₁ a₂ a₃ a₄ a₅ p₀ q₀ t₀ b₁ b₂ b₃ s

/-- Each fixed block of full degree occurs in the chosen cuspidal embedding
of a site with the indicated parity and determinant. -/
def SingleTargets {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {C : CuspidalData.{k}} {n : ℕ}
    {I : Type} {c : I → E ≃+* E} {T : ∀ j, Target F n E (c j)} (src : ∀ j, Source (T j) C) : Prop :=
  ∀ b : Block C.Class, b.degree = n → dualBlock C b = b →
    ∃ (j : I) (a : Block (FixedClass (c j))), (src j).j.block a = b ∧
      (src j).seed a.m a.label * (-1) ^ ((a.n : ℕ) - 1) = (T j).parity ∧
      ∀ χ, (T j).determinant = some χ →
        ∃ (ω : HeckeCharacter E) (R : CuspidalOperatorRealization E (a.m.val - 1)),
          R.isoClass = a.label.val ∧ R.realization.HasCentralCharacter ω ∧ ω ^ (a.n : ℕ) = χ

/-- Compare only at parameters with at least one absent site. If a site is
admissible, choose one for the companion comparison. Otherwise use the
twisted regroupings on all the remaining coordinates. -/
def SiteComparisons {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    {E : Type} [Field E] [NumberField E] [Algebra F E] [CompactSpace (AdeleQuotient E)] {C : CuspidalData.{k}} {n : ℕ}
    {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) (Z : P.SimpleSites) (R : HeckeRanks F E C)
    (c : Z.simple → E ≃+* E) (T' : ∀ j, Target F n E (c j)) (src : ∀ j, Source (T' j) C) : Prop :=
  let J := Z.family Φ U.ordinary Y.W'
  SingleTargets src ∧ ∀ ψ,
    let omitted := {e : B.J | ∃ h : e ∈ Z.simple, (src ⟨e,h⟩).Absent ψ}
    omitted.Nonempty →
    ((∃ j, (src j).Admissible ψ) → ∃ j, (src j).Admissible ψ ∧
      CompanionInputs.{k,m,v₀,w₀,b₀,a₁,a₂,a₃,a₄,a₅,p₀,q₀,t₀} J Y.W R ψ j) ∧
    ((∀ j, ¬ (src j).Admissible ψ) → ψ.val.val.card ≠ 1 →
      RetainedExpansion.{r,u,v,w,k,b₁,b₂,b₃,s} U Y Z ψ omitted)

/-- The two comparisons on the same expansion give every required shorter
identity. The single-block conclusion is an arithmetic consequence. -/
def SiteIdentitiesStatement : Prop :=
  CompanionSupportStatement.{k,m,v₀,w₀,b₀,a₁,a₂,a₃,a₄,a₅,p₀,q₀,t₀} →
  LateSiegelComparisonStatement.{k,v₀,w₀,b₀,0,0,m} → LateUnitaryPairStatement.{k,v₀,w₀,b₀,0,0,m} →
  LateSupplementRowsStatement.{a₁,a₂,a₃,a₄,a₅,p₀,m,q₀,t₀} →
  TwistedOmissionStatement.{r,u,v,w,k,b₁,b₂,b₃,s} →
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    {E : Type} [Field E] [NumberField E] [Algebra F E] [CompactSpace (AdeleQuotient E)] {C : CuspidalData.{k}} {n : ℕ}
    {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
    (_Q : Z.Spectra Φ R) (c : Z.simple → E ≃+* E) (T' : ∀ j, Target F n E (c j)) (src : ∀ j, Source (T' j) C)
    (A₀ : U.Comparison), U.AtParameters A₀ Y → R.Below n →
    SiteComparisons.{r,u,v,w,k,m,v₀,w₀,b₀,a₁,a₂,a₃,a₄,a₅,p₀,q₀,t₀,b₁,b₂,b₃,s} U Y Z R c T' src →
    let J := Z.family Φ U.ordinary Y.W'
    ∀ ψ : LinearParameters C n, (ψ.val.val.card = 1 → ∃ j, (src j).Admissible ψ) ∧
      RemainingForms J ψ {e : B.J | ∃ h : e ∈ Z.simple, (src ⟨e,h⟩).Absent ψ} (Y.W (Φ.t ψ))

end Langlands.Endoscopy.GlobalPacket.Exhaustion
