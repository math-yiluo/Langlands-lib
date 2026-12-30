import Langlands.Endoscopy.Tempered.CriticalPredictionsStatement
import Langlands.Endoscopy.Tempered.CriticalPairingStatement

/-! # The two orientations in an adelic spectral expansion -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data

namespace Langlands.Endoscopy.Tempered
open Generic Langlands.Stabilization Langlands.Stabilization.StandardModel
open Langlands.Stabilization.Global HeckeSpectrum Spectral
open Coefficient FibreComparison TwistedBalance
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Spectral.AdelicTwist.Stability
open Spectral.Theorem HeckeRealization
open StandardModel.ParameterImage EllipticFamilies HeckeDiagram CriticalBalance
open Langlands.CompactIwasawa
open Langlands.Endoscopy.Classification WeakGlobalization HarmonicAnalysis

universe B V₁ p₁ p₂ p₃ r₁ u₁ v₁ w₁ t l z y d₁ a₁ b₁ c₁ y₁ n₁ g₁ b₂ z₂ uχ
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000

open CriticalTrace FamilyCompanion ExceptionalExpansion Langlands.Archimedean
open Langlands.Global.AdelicFunctoriality

/-- The ordinary tests use the zero extension of one prediction on the
cover for both choices of distinguished site. The result uses the
prediction in `CriticalRow.Predictions` with its actual predicate. -/
def CriticalOrientationsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
    {C : CuspidalData.{B}} {n : ℕ} {X₀ : HeckeStage F} {Φ : HeckeParameter X₀ E C n}
    {Idx : Type u₁} {A : Diagram.{r₁,u₁} F Idx} {D : HeckeDiagram A}
    [IsAffineHom X₀.G.X.hom] [LocallyOfFiniteType X₀.G.X.hom]
    {K : AdelicLevels F X₀.G} {ram : Finset (FinitePlace F)} {I : Type w₁}
    {T : AdelicTwist F X₀.G} {S : AdelicSpectrum.{v₁,w₁} T K ram I}
    {B : AdelicEndoscopicFamily.{v₁,w₁,v₁,w₁,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X₀.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R₀ : HeckeRanks F E C}
    (Q₀ : Z.Spectra Φ R₀) (h : D.Inputs) (φ : LinearParameters C n)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0}) (σ : SigmaStatement),
    let J := Z.family Φ h Y.W'
    letI := Z.affine
    letI := Z.finiteType
    ∀ (e v : J.simple)
    {R : Type V₁} [Group R] {Rv : Type V₁} [Group Rv]
    {ψ : ParameterImage (datumLGroup (J.datum e.val)) R}
    {ψv : ParameterImage (datumLGroup (J.datum v.val)) Rv} {p pv : FinitePlace F} {q : Place F}
    (X : ComponentForms ψ (P.system.Y e.val).D (J.σ e.val) p)
    (Xv : ComponentForms ψv (P.system.Y v.val).D (J.σ v.val) pv)
    (Q : CriticalPlace.{0,V₁,t,l,z,y} X q)
    (unitary : Prop) {Ω : Type uχ} [AddCommGroup Ω] (χ : SiteParity.Data C J.simple Ω)
    (j : J.simple) (U₀ : Finset J.simple) (cov : Cover J φ χ j U₀)
    (double : Prop) (M : ∀ b : J.simple, b ∈ U₀ → J.system.Test b.val →ₗ[ℂ] ℂ),
    let M₀ := fun b : J.simple => if h : b ∈ U₀ then M b h else 0
    let tests := atExpansion.{B,V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁} Y Q₀ h φ hs ha σ M₀
    (j = e ∧ χ.character v = χ.character e ∨ j = v ∧ χ.character e = χ.character v) →
    e.val ≠ v.val →
    double → P.modelOrder = 2 →
    (unitary → (∃ (m : ℕ) (f : (ComplexGL m × ComplexGL m) ≃* B.L.dual),
        Continuous f ∧ HasTwist B.L f (fun x => (UnitaryExtension.theta m x.2, UnitaryExtension.theta m x.1))) ∧
      (∀ x ∈ B.L.dual, (J.datum e.val).s ^ 2 * x = x * (J.datum e.val).s ^ 2) ∧
      (∀ x ∈ B.L.dual, (J.datum v.val).s ^ 2 * x = x * (J.datum v.val).s ^ 2)) →
    (¬unitary → centreH (J.datum e.val) ≤ center B.L.toMatrixLGroup ∧
      centreH (J.datum v.val) ≤ center B.L.toMatrixLGroup ∧
      InnerLifts ψ ∧ InnerLifts ψv) →
    tests.regroup e X → tests.regroup v Xv →
    CriticalTrace.Block.{B,b₂,z₂} J e → CriticalTrace.Block.{B,b₂,z₂} J v →
    Q.packet.Spectrum → Q.packet.RelativeLabels → Nonempty (RankOneBlock Xv.barred.group) →
    neutral ψv.centralizer = ψv.centralizer →
    (let t₀ := Φ.t φ
    let c₀ := Φ.c φ
    let Y := CriticalPlace.atMember hs ha J.system e.val Q (fun _ => 1)
    FamilySystem.AtPlace.Inducing.{0,0,0,0,0,0,t,l,z,y,y₁,n₁,g₁} Y ∧
    ∃ (U : CompanionAction.{0} (J.volume v.val) ((P.system.Y v.val).D.symmetric (J.σ v.val)))
      (Bv : U.Decomposition.{0,0}), IsConnectedReductive (P.system.Y v.val).G ∧ U.induction.PreservesInner ∧
    (∀ f g, U.levi ((P.system.Y v.val).D.prodAt (J.σ v.val) (.inr pv) Xv.split f g) =
      Xv.endoHere 1 f * Xv.endoAway 1 g) ∧
    (∀ f g, U.twisted ((P.system.Y v.val).D.prodAt (J.σ v.val) (.inr pv) Xv.split f g) =
      Xv.opHere 1 f * Xv.opAway 1 g) ∧
    (∀ he : Function.Surjective (J.system.member e.val), ∃ π : J.Models t₀ c₀,
      let T := FamilyTraces.expansion J t₀ c₀ U₀ hs ha e.val he X (cov.covers t₀) π
      FamilyCompanion.FiniteRange T v.val U ∧
      ∀ πv : FamilyCompanion.Models T v.val U Bv, FamilyCompanion.OnSummands T v.val U Bv πv →
      FamilyTraces.FactorPlaces.{0,0,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁} P.system J.datum J.ell J.σ Y
        (FamilyCompanion.expansion T v.val U hs Xv 1 Bv πv))) →
    CriticalTrace.Pair.{B,V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁,b₂,z₂}
      hs ha J φ
        ((onSupport.{B,V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁} Y Q₀ h φ hs ha σ
          (predict J U₀ j double M)).chosen χ.character j) e v X Xv Q unitary

end Langlands.Endoscopy.Tempered
