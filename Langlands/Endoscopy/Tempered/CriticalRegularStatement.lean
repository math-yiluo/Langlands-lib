import Langlands.Endoscopy.Tempered.CriticalWeightsStatement
import Langlands.Endoscopy.Tempered.CriticalLabelsStatement
import Langlands.Stabilization.StandardModel.EllipticFamilies
import Langlands.Stabilization.StandardModel.FamilyCofinal

/-! # The regular comparison on a realized multiblock row -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Generic Parameter Data MokComponents
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global Coefficient
open Langlands.Global Langlands.Global.AdelicFunctoriality
open TwistedBalance CriticalBalance EllipticFamilies

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ t l z y M d₁ a₁ b₁ c₁ y₁ n₁ g₁

/-- Results used at a regular row, including the two cofinality implications
and the conversion from individual spectral terms to weighted identities. -/
structure CriticalFamilyLemmas : Prop where
  kernel : CriticalKernelStatement.{u,v,w,i,g,r,o,a,I,B,O,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,U₁,V₁,t,l,z,y}
  realization : CriticalRealizationStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
    U₁,V₁,t,l,z,y,M}
  weights : CriticalWeightsStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,U₁,V₁,M}
  row : StandardRowStatement.{u,v,w,i,g,r,o,a,I,x}
  barred : BarredWeightsStatement.{U₁,V₁,I}
  coeff : CriticalCoefficientsStatement.{U₁,V₁}
  ker : KerOneStatement
  kappa : KappaOrdersStatement.{U₁}
  plane : PlaneWeightsStatement.{U₁,V₁,I}
  components : CriticalComponentsStatement.{U₁,V₁,I}
  signs : ComponentSignsStatement.{U₁,V₁,I}
  torus : TorusEllipticStatement.{I}
  blocks : PlaneBlocksStatement.{U₁,V₁,I}
  mok : MokSignsStatement.{I,I}
  weyl : WeylWeightsStatement
  rank : RankOneStatement.{U₁,V₁}
  forms : ComponentFormsStatement.{U₁,V₁,I}
  image : ParameterImageStatement.{U₁,V₁,I}
  finite : FiniteSlicesStatement
  infinite : InfiniteSlicesStatement
  tests : PlaceTestsStatement
  hecke : FamilyHeckeStatement.{B,M,U₁,U₁,V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁}
  probes : FamilyHeckeLemmas.{B,M,U₁,U₁,V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁}
  cofinal : FamilyCofinalStatement.{B,M,U₁,U₁,V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁}
  rows : FamilyCofinalLemmas.{B,M,U₁,U₁,V₁,d₁,a₁,b₁,c₁,y₁,n₁}
  place : FamilyPlaceStatement.{U₁,V₁,I,t,l,z,y,U₁,M,0,M,M,M,0}
  critical : CriticalPlaceStatement.{U₁,V₁,I,t,l,z,y}
  two : TwoPlaceProductStatement
  packet : LiftedPacketStatement.{t,l,z,y}
  balance : CriticalBalanceStatement.{B,M,U₁,U₁,V₁}
  elliptic : EllipticFamiliesStatement.{B,M,U₁,V₁,t,l,z}

set_option maxHeartbeats 1800000 in
/-- At a tested infinite place construct the pairs in the coordinates of the
row. Only the local packet equations at that place are needed in addition to
the separated products, the spectral inputs and the two comparisons. -/
def CriticalRegularStatement : Prop :=
  CriticalFamilyLemmas.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
    U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁} →
  CriticalSpectralStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
    U₁,V₁,t,l,z,y,M,U₁} → CriticalLabelsStatement.{I} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0}) (σ : SigmaStatement)
    {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple),
    E.regime = .regular → 2 ≤ Fintype.card E.index →
  ∀ {Z : HeckeStage E.setting.K} {Idx : Type M} {H : HeckeSystem Z Idx}
    {D : HeckeParameter Z E.setting.E E.setting.C E.setting.N} {C' : ℝ → H.Classes}
    {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (e : J.simple)
    {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group) (A : E.Realization J e ξ)
    (Ac : Coefficient.GlobalData E.setting.K (J.datum e.val)), StandardModel.SimpleTwist Ac →
    let φ := E.linear assembled deg
    let t₀ := D.t φ
    let c₀ := D.c φ
    ∀ (res : J.Resolutions) (U₀ : Finset J.simple) (cov : FamilyTraces.Covers J t₀ c₀ U₀),
    H.Admissible → H.SymmetricTransfer J.σ → J.system.Lifts e.val → res.SpectralBounds t₀ c₀ →
    (∀ b, (H.Y b).D.X = ⊥) →
    (∀ b : J.simple, (J.stage b).D.Covers (H.M b.val).T.transfer.val t₀ c₀) →
    (E.L.series = .mok → Subsingleton (J.datum e.val).Out ∧ ∀ b ∈ U₀, H.iota b.val = 1 / 2) →
    ∃ (T : A.Selection) (he : Function.Surjective (J.system.member e.val)) (j : E.D.A),
    T.τ j ∈ E.setting.V ∧
    ∀ j', (j' = j ∨ E.L.series = .mok) → T.τ j' ∈ E.setting.V →
    let D₀ := T.data σ.2.1 j'
    let ψ := D₀.ψ
    let q := A.places.loc (.inl (.inr j'))
    (E.setting.diagram A.p).KernelTest (T.τ j') ∧ D₀.hecke.Splits D₀.symm q ∧
    ((∀ (ρ : E.L.signs.raw →+ Additive ψ.Components) (α : E.A.S ≃ ψ.Components),
      ReadsDeterminants T.det ρ → (∀ t, α (E.A.project t) = (ρ t).toMul) →
      ∃ R : A.places.LocalForms ψ (fun i => α i.val),
      ∀ (X : ComponentForms ψ D₀.hecke D₀.symm E.places.u₀) (C : ψ.Components → A.places.Joint j'),
        X.barred = D₀.barred → X.adjoint = A.adjoint → HEq X.roots A.roots →
        X.Identities hs ha → R.Separated j' C X → R.Products A.admissible X →
        (∃ M₀, Balanced J φ M₀ ∧ ClassicalComparison J φ M₀ hs ha σ e Ac X ∧ Away J φ M₀ {e.val}) ∧
        ∃ Q : CriticalPlace.{U₁,V₁,t,l,z,y} X q,
          Q.op = R.operatorForms j' C ∧ Q.endo = R.endoscopicForms j' C ∧
          (∀ x f, (Q.op x).atPlaceForm D₀.hecke D₀.symm f = Q.packet.op (Q.loc x) f ∧
            (Q.endo x).atPlaceForm D₀.hecke D₀.symm f = Q.packet.endo (Q.loc x) f) ∧
          Q.packet.Spectrum ∧ Q.packet.RelativeLabels ∧
          Nonempty (KernelCoordinates (E.setting.diagram A.p) (T.τ j') Q T.det) ∧
          let Y := CriticalPlace.atMember hs ha J.system e.val Q (fun _ => 1)
          FamilySystem.AtPlace.Inducing.{U₁,M,0,0,0,0,t,l,z,y,y₁,n₁,g₁} Y ∧
          ∃ π : J.Models t₀ c₀, FamilyTraces.FactorPlaces.{M,U₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁}
            H J.datum J.ell J.σ Y (FamilyTraces.expansion J t₀ c₀ U₀ hs ha e.val he X cov π)) →
      D₀.Produces.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,M,t,l,z,U₁,V₁} hs ha)

end Langlands.Endoscopy.Tempered
