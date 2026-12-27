import Langlands.Endoscopy.Tempered.CriticalRealizationStatement
import Langlands.Stabilization.Global.HeckeProductBlocks
import Langlands.Stabilization.Global.SupplementaryProducts
import Langlands.Stabilization.StandardModel.ExceptionalExpansion

/-! # Exceptional production on the realized parameter -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Generic Parameter Parameter.GlobalGL Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global
open Langlands.Global Langlands.Analysis.OperatorIdeals

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ t l z M d₁ a₁ b₁ c₁ y₁

open MokComponents Coefficient TwistedBalance CriticalBalance EllipticFamilies
open FamilyCompanion ExceptionalExpansion
open Langlands.Archimedean

set_option maxHeartbeats 1800000 in
/-- Rank-one rows outside the doubled pair. The place index can be chosen
freely. The positivity argument uses the full augmented expansion. -/
def CriticalExceptionalStatement : Prop :=
  FamilyTracesStatement.{B,M,U₁,U₁,V₁} → HeckeFamilyStatement.{U₁,M,0,0,0,M,M} →
  LeadingOrbitSumsStatement.{M,M,0,0,0} → CriticalBalanceStatement.{B,M,U₁,U₁,V₁} →
  ExceptionalExpansionStatement.{U₁,V₁,U₁,M,0,M,M,0,M,M} → ExceptionalLeviStatement.{M,M,0} →
  CompanionTraceStatement.{U₁,V₁,0,M} → ExceptionalFamiliesStatement.{B,M,U₁,V₁,M} →
  RankOneStatement.{U₁,V₁} →
  HeckeLevelsStatement → FamilyProjectionStatement.{U₁,M,0,0,0,M,M} →
  HeckeWeightsStatement.{B,M,U₁} → HeckeMultiplicityStatement.{0} →
  HeckePositiveStatement.{U₁,M,0,M,0} → HeckeProductBlocksStatement.{U₁,M,0,M,0,d₁,a₁,b₁,c₁,y₁} →
  ProductLemmas.{U₁,M,0,M,0,d₁,a₁,b₁,c₁,y₁} → HilbertSumTraceStatement.{0,M} →
  ∀ (h : SigmaStatement)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0})
    {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple),
    E.regime ≠ .regular → ¬ E.Single →
    ∀ {Z : HeckeStage E.setting.K} {Idx : Type M} {H : HeckeSystem Z Idx}
    {D : HeckeParameter Z E.setting.E E.setting.C E.setting.N} {C' : ℝ → H.Classes}
    {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (e : J.simple)
    {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group) (A : E.Realization J e ξ)
    (sel : A.Selection) (j : E.D.A) (D₀ : Coefficient.GlobalData E.setting.K (J.datum e.val)),
    let G := sel.data h.2.1 j
    let ψ := G.ψ
    let φ := E.linear assembled deg
    let t₀ := D.t φ
    let c₀ := D.c φ
    ∀ (res : J.Resolutions) (U₀ : Finset J.simple)
      (cov : FamilyTraces.Covers J t₀ c₀ U₀),
      H.Admissible → H.SymmetricTransfer J.σ → J.system.Lifts e.val →
      res.SpectralBounds t₀ c₀ →
      e ∈ U₀ → (E.L.series = .mok → Subsingleton (J.datum e.val).Out) →
      ∃ (he : Function.Surjective (J.system.member e.val)) (π : J.Models t₀ c₀),
      (∀ (ρ : E.L.signs.raw →+ Additive ψ.Components) (α : E.A.S ≃ ψ.Components),
        ReadsDeterminants sel.det ρ → (∀ t, α (E.A.project t) = (ρ t).toMul) →
        ∃ R : A.places.LocalForms ψ (fun i => α i.val),
        ∀ (X : ComponentForms ψ G.hecke G.symm E.places.u₀) (C : ψ.Components → A.places.Joint j),
        X.barred = G.barred → X.adjoint = A.adjoint → HEq X.roots A.roots →
        X.Identities hs ha → R.Separated j C X → R.Products A.admissible X →
        ∃ M₀, Balanced J φ M₀ ∧ ClassicalComparison J φ M₀ hs ha h e D₀ X ∧
        Nonempty (RankOneBlock X.barred.group) ∧ Away J φ M₀ {e.val} ∧
        let Q := FamilyTraces.families J t₀ c₀ U₀ hs ha e.val he X
        let G₀ := FamilyTraces.expansion J t₀ c₀ U₀ hs ha e.val he X cov π
        let b₀ := classicalConstant (outerStabilizer (J.datum e.val) ψ) ψ.Components
        let c := arthurCoefficient D₀ * b₀ / 4
        ∃ (P₀ : ExceptionalLevi.Packet.{M} (X.terms hs ha))
          (T : P₀.I → CompanionAction.{0} (G₀.volume e.val) ((H.Y e.val).D.symmetric (J.σ e.val)))
          (B₀ : ∀ i, (T i).Decomposition.{0,M}),
          ExceptionalLevi.Expansions P₀ Q T (member G₀ e.val) ∧ Active G₀ e.val P₀ T ∧
          (∀ i, FiniteRange G₀ e.val (T i)) ∧
          (∀ hn π', FamilySystem.PositiveExpansion.Localizes.{U₁,M,0,M,0,d₁,a₁,b₁,c₁,y₁}
            (ExceptionalExpansion.expansion G₀ e.val P₀ T B₀ c hn π').positive)) →
        G.Produces.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,M,t,l,z,U₁,V₁} hs ha

end Langlands.Endoscopy.Tempered
