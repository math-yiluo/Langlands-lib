import Langlands.Endoscopy.Tempered.CriticalGlobalStatement
import Langlands.Endoscopy.Tempered.CriticalKernelStatement
import Langlands.Stabilization.StandardModel.FamilyTraces
import Langlands.Stabilization.StandardModel.FamilyPlace
import Langlands.Stabilization.Global.HeckeFamilyCount

/-! # The spectral side at the parameter and place of a critical row -/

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
universe U₁ V₁ t l z y M A

/-- The parameter of the Hecke comparison is the seed itself, at the
degree of the trace setting and over its cuspidal data. -/
def CriticalRow.linear {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple) :
    LinearParameters E.setting.C E.setting.N :=
  ⟨⟨E.setting.seed, deg.seed.trans deg.global_eq.symm⟩, by
    change GlobalGL.SelfDual E.setting.C E.setting.seed
    rw [E.seed]
    exact assembled.fixed⟩

/-- Take the Hecke radius and class of the assembled parameter. Select a
place before the component forms are constructed. At that place produce
the spectral and supplementary inputs on the very same global terms. -/
def CriticalSpectralStatement : Prop :=
  CriticalKernelStatement.{u,v,w,i,g,r,o,a,I,B,O,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,U₁,V₁,t,l,z,y} →
  FamilyTracesStatement.{B,M,A,U₁,V₁} →
  HeckeFamilyStatement.{A,M,0,0,0,M,M} → HeckeLevelsStatement →
  FamilyProjectionStatement.{A,M,0,0,0,M,M} → HeckeWeightsStatement.{B,M,A} →
  HeckeMultiplicityStatement.{0} → LeadingOrbitSumsStatement.{M,M,0,0,0} →
  HeckePositiveStatement.{A,M,0,M,0} →
  FamilyPlaceStatement.{U₁,V₁,I,t,l,z,y,A,M,0,M,M,M,0} →
  CriticalPlaceStatement.{U₁,V₁,I,t,l,z,y} → TwoPlaceProductStatement →
  LiftedPacketStatement.{t,l,z,y} → OperatorTraceLinearityStatement.{y} →
  CriticalComponentsStatement.{U₁,V₁,I} → ComponentSignsStatement.{U₁,V₁,I} →
  TorusEllipticStatement.{I} →
  SupplementaryTracesStatement.{A,M,0,0,0,M,M,0,0,t,l,z,M,0,y} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0})
    {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple)
    (p : E.setting.Lift), E.setting.standard p = E.setting.seed →
    Finite (Subgroup.center (E.setting.centralizer p)) →
  ∀ {Z : HeckeStage E.setting.K} {Idx : Type M} {H : HeckeSystem Z Idx}
    {D : HeckeParameter Z E.setting.E E.setting.C E.setting.N} {C' : ℝ → H.Classes}
    {V₀ : Type A} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (e : J.simple)
    (places : PurePlaces E.D (H.Y e.val).G E.places.u₀)
    (τ : E.D.A ≃ NumberField.InfinitePlace E.setting.K),
    (∀ j, places.loc (.inl (.inr j)) = .inl (τ j)) →
    let φ := E.linear assembled deg
    let t₀ := D.t φ
    let c₀ := D.c φ
    ∀ (res : J.Resolutions) (U₀ : Finset J.simple)
      (cov : FamilyTraces.Covers J t₀ c₀ U₀),
      H.Admissible → H.SymmetricTransfer J.σ → J.system.Lifts e.val →
      res.SpectralBounds t₀ c₀ →
      ∃ (he : Function.Surjective (J.system.member e.val)) (π : J.Models t₀ c₀) (j : E.D.A),
      τ j ∈ E.setting.V ∧
      ∀ j', (j' = j ∨ E.L.series = .mok) → τ j' ∈ E.setting.V →
      (E.setting.diagram p).KernelTest (τ j') ∧
      ∀ {W₀ : Type U₁} [Group W₀] {L : MatrixLGroup W₀} {R₀ : Type V₁} [Group R₀]
        {ψ : ParameterImage L R₀} (d₀ : Determinants E.L.signs ψ)
        (X : ComponentForms ψ (H.Y e.val).D (J.σ e.val) E.places.u₀)
        (Q : CriticalPlace.{U₁,V₁,t,l,z,y} X (places.loc (.inl (.inr j')))),
        ψ.Generic → X.Identities hs ha → Q.Realizes → Q.packet.Spectrum → Q.packet.RelativeLabels →
        Finite ψ.scalars → Rotations d₀ → KernelCoordinates (E.setting.diagram p) (τ j') Q d₀ →
        let F := FamilyTraces.families J t₀ c₀ U₀ hs ha e.val he X
        let T := FamilyTraces.expansion J t₀ c₀ U₀ hs ha e.val he X cov π
        (∀ ε, Q.packet.Expansions ε → T.Isolates (Q.expansion hs ha ε)) →
        (∀ S₀ : Finset Q.packet.T, ∀ ρ ∈ S₀, ∃ f, ∀ σ ∈ S₀,
          (Q.packet.basis σ).value f = if σ = ρ then 1 else 0) →
        (∀ Y, F.spectral.lhs Y = ∑' g, J.traced t₀ c₀ g Y) ∧
        ∃ ε, Q.packet.Expansions ε ∧ FamilyPlace.Ready F.spectral (Q.expansion hs ha ε) ∧
          ∀ b₀ : ℂ, (∀ Y, (∑' g, J.traced t₀ c₀ g Y) =
            b₀ * (X.terms hs ha).signedSum (X.terms hs ha).ell (F.member Y)) →
            ∀ e' : J.simple, J.fibre t₀ c₀ e' = ∅

end Langlands.Endoscopy.Tempered
