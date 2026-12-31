import Langlands.Endoscopy.Classification.LateSiegelComparison

/-! # The two simple unitary embeddings on compatible tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Stabilization.Global

namespace Langlands.Endoscopy.Classification
open HeckeSpectrum Late.Siegel
universe u v w b i r m

namespace Late.Siegel
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}
    {P : HeckeParameter Z K A N} {E : Type i} {W : Type r} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {B : HeckeSystem Z E}
    {C' : ℝ → B.Classes} {J : B.SimpleFamily P C' L a}

/-- Simple data distinguished by the signs of the two embeddings, with
common image of the Levi projections. In odd degree this is the zero space. -/
structure UnitaryPair (d e : J.simple) (M : Type m) [AddCommGroup M] [Module ℂ M] where
  sign : J.simple ↪ Bool
  distinct : d ≠ e
  weights : ∀ k : J.simple, B.iota k.val = (2 : ℂ)⁻¹
  left : Tests J d →ₗ[ℂ] M
  right : Tests J e →ₗ[ℂ] M
  ontoLeft : Function.Surjective left
  ontoRight : Function.Surjective right
  odd : Odd N → Subsingleton M

namespace UnitaryPair
variable {d e : J.simple} {M : Type m} [AddCommGroup M] [Module ℂ M] (G : UnitaryPair d e M)

/-- The second simple contribution evaluated at a chosen preimage. -/
def other (ψ : LinearParameters A N) (z : M) : ℂ := value ψ e (G.ontoRight z).choose

/-- The compatible families span the pairs agreeing over the common image. -/
def Spans (R : HeckeRanks F K A) (ψ : LinearParameters A N) (C : ℝ → Z.U.ClassParts Z.D)
    (target : Tests J d →ₗ[ℂ] ℂ) : Prop :=
  ∀ f g, G.left f = G.right g → (f,g) ∈ Submodule.span ℂ (matched.{u,v,w,b,i,r} R ψ C d e target)

end UnitaryPair
end Late.Siegel

/-- Stable comparison at the two unitary embeddings. -/
def LateUnitaryPairStatement : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}
    (P : HeckeParameter Z K A N) (R : HeckeRanks F K A) (ψ : LinearParameters A N),
    R.Below N → P.Separates → Function.Injective P.c → Elliptic A ψ.val.val →
    ∀ {E : Type i} {W : Type r} [Group W] [TopologicalSpace W]
      {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
      (B : HeckeSystem Z E) (C : ℝ → Z.U.ClassParts Z.D) (C' : ℝ → B.Classes)
      (J : B.SimpleFamily P C' L a) (d e : J.simple)
      {M : Type m} [AddCommGroup M] [Module ℂ M]
      (G : UnitaryPair d e M) (target : Tests J d →ₗ[ℂ] ℂ),
      B.Specializes P id C C' → G.Spans.{u,v,w,b,i,r,m} R ψ C target →
      (∀ k : J.simple, k = d ∨ k = e) ∧
      ∃ Λ : M →ₗ[ℂ] ℂ, G.other ψ = ⇑Λ ∧
        (∀ f, value ψ d f = target f - Λ (G.left f)) ∧
        (∀ g, value ψ e g = Λ (G.right g)) ∧
        (Odd N → Λ = 0 ∧ value ψ d = target ∧ value ψ e = 0)

end Langlands.Endoscopy.Classification
