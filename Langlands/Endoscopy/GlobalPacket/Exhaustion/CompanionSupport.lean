import Langlands.Endoscopy.GlobalPacket.Exhaustion.OmittedSites
import Langlands.Endoscopy.Classification.LateSiegelDefect
import Langlands.Endoscopy.Classification.LateUnitaryPair

/-! # Support away from the principal simple site at an elliptic parameter -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6300
set_option maxHeartbeats 7500000
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Stabilization.Global
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.Late.Siegel

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open HeckeSpectrum
universe k m v w b a₁ a₂ a₃ a₄ a₅ p q t

/-- Data on an enlarged family that test the second simple contribution.
The first factor may be detected independently or pulled from a test in
the kernel of restriction to the common Levi. -/
def CompanionTest {X : Type*} {M : Type m} [Zero M] (actual target : X → ℂ)
    (left : X → M) (other : M → ℂ) : Prop :=
  ∃ (U : Type p) (first : U → ℂ) (Y : Late.Supplement.System.{a₁,a₂,a₃,a₄,a₅})
    (D : Y.Expansion U M), Y.LeadingTests ∧ Y.Relation D.c D.δ ∧
    Nonempty (D.TensorSeries.{a₁,a₂,a₃,a₄,a₅,p,m,q,t} first other) ∧
    ((∃ u, first u ≠ 0) ∨ ∃ (x : X) (u : U) (z : ℂ),
      left x = 0 ∧ target x ≠ 0 ∧ actual x = z * first u)

/-- A determinant which singles out one site, or a comparison at two
sites with the indicated supplementary tests. -/
def CompanionInputs {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {A : CuspidalData.{k}} {N : ℕ} {Z : HeckeStage F}
    {E : Type} {W : Type} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {B : HeckeSystem Z E}
    {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a)
    (C : ℝ → Z.U.ClassParts Z.D) (R : HeckeRanks F K A) (ψ : LinearParameters A N) (d : J.simple) : Prop :=
  (∃ G : J.Determinants, P.HasDeterminant ψ (G.η d) ∧ (G.η d ≠ 1 ∨ Odd N)) ∨
  ∃ (e : J.simple) (M : Type m) (_ : AddCommGroup M) (_ : Module ℂ M)
    (target : Tests J d →ₗ[ℂ] ℂ),
    (∃ G : Pair ψ d e M, G.Spans.{k,v,w,b,0,0,m} R C target ∧
      CompanionTest.{m,a₁,a₂,a₃,a₄,a₅,p,q,t,0} (value ψ d) target G.left G.other) ∨
    (∃ G : UnitaryPair d e M, G.Spans.{k,v,w,b,0,0,m} R ψ C target ∧
      (Even N → CompanionTest.{m,a₁,a₂,a₃,a₄,a₅,p,q,t,0} (value ψ d) target G.left (G.other ψ)))

/-- At an elliptic parameter all other simple stable forms vanish on the
symmetric tests. Any subset of these coordinates may then be dropped in
the family identity without changing the product terms. -/
def CompanionSupportStatement : Prop :=
  LateSiegelComparisonStatement.{k,v,w,b,0,0,m} → LateUnitaryPairStatement.{k,v,w,b,0,0,m} →
  LateSupplementRowsStatement.{a₁,a₂,a₃,a₄,a₅,p,m,q,t} →
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {A : CuspidalData.{k}} {N : ℕ} {Z : HeckeStage F}
    {E : Type} {W : Type} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {B : HeckeSystem Z E}
    {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a)
    (C : ℝ → Z.U.ClassParts Z.D) (R : HeckeRanks F K A) (ψ : LinearParameters A N) (d : J.simple),
    R.Below N → P.Separates → Function.Injective P.c → Elliptic A ψ.val.val →
    B.Specializes P id C C' → CompanionInputs.{k,m,v,w,b,a₁,a₂,a₃,a₄,a₅,p,q,t} J C R ψ d →
    (∀ e : J.simple, e ≠ d → value ψ e = 0) ∧
    ∀ D : Set E, D ⊆ J.simple → d.val ∉ D → RemainingForms J ψ D (C (P.t ψ))

end Langlands.Endoscopy.GlobalPacket.Exhaustion
