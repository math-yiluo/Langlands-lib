import Langlands.Endoscopy.Tempered.CriticalPreparedStatement
import Langlands.Stabilization.StandardModel.RankOneCover

/-! # The rank-one Arthur comparison without a paired expansion -/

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
universe V₁ t l z y d₁ a₁ b₁ c₁ y₁ n₁ g₁
open MokComponents Coefficient TwistedBalance CriticalBalance EllipticFamilies
open FamilyCompanion ExceptionalExpansion
open Langlands.Archimedean
open Langlands.Endoscopy.Classification
open scoped NumberField
open CriticalTrace Langlands.Global.AdelicFunctoriality Langlands.GroupScheme
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
universe b₂ z₂

/-- Local products and the exceptional expansion at the selected site.
Only the off-site tests are required at the other indices. -/
def CriticalRow.Unpaired
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0}) (σ : SigmaStatement)
    {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple)
      {Z : HeckeStage E.setting.K} {Idx : Type} {H : HeckeSystem Z Idx}
      {D : HeckeParameter Z E.setting.E E.setting.C E.setting.N} {C' : ℝ → H.Classes}
      {V₀ : Type} [Group V₀] [TopologicalSpace V₀]
      {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
      (J : H.SimpleFamily D C' N a₀) (e : J.simple)
      {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group) (A : E.Realization J e ξ)
      (tests : Criteria.{B,V₁} J) : Prop :=
    let φ := E.linear assembled deg
    let t₀ := D.t φ
    let c₀ := D.c φ
    ∃ (sel : A.Selection) (j : E.D.A) (D₀ : Coefficient.GlobalData E.setting.K (J.datum e.val)),
      let G := sel.data σ.2.1 j
      let ψ := G.ψ
      StandardModel.SimpleTwist D₀ ∧ CriticalTrace.Block.{B,b₂,z₂} J e ∧
      Nonempty (RankOneCover ψ.centralizer) ∧
      ∃ (U₀ : Finset J.simple)
        (cov : FamilyTraces.Covers J t₀ c₀ U₀),
        e ∈ U₀ ∧
        ∀ (he : Function.Surjective (J.system.member e.val)) (π : J.Models t₀ c₀),
        (∀ (ρ : E.L.signs.raw →+ Additive ψ.Components) (α : E.A.S ≃ ψ.Components),
          ReadsDeterminants sel.det ρ → (∀ t, α (E.A.project t) = (ρ t).toMul) →
          ∃ R : A.places.LocalForms ψ (fun i => α i.val),
          ∀ (X : ComponentForms ψ G.hecke G.symm E.places.u₀) (C : ψ.Components → A.places.Joint j),
          X.barred = G.barred → X.adjoint = A.adjoint → HEq X.roots A.roots →
          X.Identities hs ha → R.Separated j C X → R.Products A.admissible X →
          tests.regroup e X ∧
          let Q := FamilyTraces.families J t₀ c₀ U₀ hs ha e.val he X
          let G₀ := FamilyTraces.expansion J t₀ c₀ U₀ hs ha e.val he X cov π
          let b₀ := classicalConstant (outerStabilizer (J.datum e.val) ψ) ψ.Components
          let c := arthurCoefficient D₀ * b₀ / 4
          ∃ (P₀ : ExceptionalLevi.Packet.{0} (X.terms hs ha))
            (T : P₀.I → CompanionAction.{0} (G₀.volume e.val) ((H.Y e.val).D.symmetric (J.σ e.val)))
            (B₀ : ∀ i, (T i).Decomposition.{0,0}),
            ExceptionalLevi.Expansions P₀ Q T (member G₀ e.val) ∧ Active G₀ e.val P₀ T ∧
            (∀ i, FiniteRange G₀ e.val (T i)) ∧
            (∀ hn π', FamilySystem.PositiveExpansion.Localizes.{0,0,0,0,0,d₁,a₁,b₁,c₁,y₁}
              (ExceptionalExpansion.expansion G₀ e.val P₀ T B₀ c hn π').positive))

/-- Include the singleton when the alternate site does not admit a reflection. -/
def CriticalUnpairedStatement : Prop :=
  FamilyHeckeLemmas.{B,0,0,0,V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0}) (σ : SigmaStatement)
    {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple)
      {Z : HeckeStage E.setting.K} {Idx : Type} {H : HeckeSystem Z Idx}
      {D : HeckeParameter Z E.setting.E E.setting.C E.setting.N} {C' : ℝ → H.Classes}
      {V₀ : Type} [Group V₀] [TopologicalSpace V₀]
      {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
      (J : H.SimpleFamily D C' N a₀) (e : J.simple)
      {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group) (A : E.Realization J e ξ)
      (tests : Criteria.{B,V₁} J) (M₀ : ∀ j : J.simple, J.system.Test j.val →ₗ[ℂ] ℂ),
    E.L.series = .arthur → E.regime ≠ .regular →
    Ready.{B,V₁,b₂,z₂} J hs ha σ (E.linear assembled deg) M₀ tests →
    (∀ j : J.simple, j.val ∉ ({e.val} : Finset Idx) → tests.other j) →
    E.Unpaired.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,d₁,a₁,b₁,c₁,y₁,b₂,z₂} hs ha σ assembled deg J e ξ A tests →
    E.Reads ∧ Signs.ArthurCase.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,0,0,0,0,0,0,t,l,z}
      E.A E.regime E.D

end Langlands.Endoscopy.Tempered
