import Langlands.Endoscopy.Tempered.CriticalPreparedStatement

/-! # Regrouping at the selected sites of the critical comparison -/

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
universe uχ

/-- Only the selected regroupings are tested. Each of the selected sites
must have the same determinant character as the distinguished one. -/
def CriticalTrace.Criteria.chosen
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{B}} {n : ℕ} {Z : HeckeStage F} {Idx : Type}
    {H : HeckeSystem Z Idx} {D : HeckeParameter Z K A n} {C' : ℝ → H.Classes}
    {V₀ : Type} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    {J : H.SimpleFamily D C' N a₀} (tests : Criteria.{B,V₁} J)
    {Ω : Type uχ} (χ : J.simple → Ω) (e : J.simple) : Criteria.{B,V₁} J where
  other _ := True
  regroup := @fun j _ _ _ _ X => tests.regroup j X ∧ χ j = χ e

/-- Combine the selected tests with control off the selected site or pair.
The order of the two sites in the paired comparison is plane first. -/
def CriticalChosenStatement : Prop :=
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
      (tests : Criteria.{B,V₁} J) {Ω : Type uχ} (χ : J.simple → Ω),
    let rest := ∀ j : J.simple, j.val ∉ ({e.val} : Finset Idx) → tests.other j
    (E.regime = .regular → 2 ≤ Fintype.card E.index → rest) →
    (∀ b : J.simple, b ≠ e → χ b = χ e →
      ∀ j : J.simple, j.val ∉ ({e.val, b.val} : Finset Idx) → tests.other j) →
    (E.regime ≠ .regular → ¬ E.Single → rest) →
    E.Branches.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁,b₂,z₂} hs ha σ assembled deg J e ξ A (tests.chosen χ e) →
    E.Branches.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁,b₂,z₂} hs ha σ assembled deg J e ξ A tests

end Langlands.Endoscopy.Tempered
