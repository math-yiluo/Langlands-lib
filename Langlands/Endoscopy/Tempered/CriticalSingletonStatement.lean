import Langlands.Endoscopy.Tempered.CriticalDoubleStatement
import Langlands.Endoscopy.Tempered.CriticalRegularStatement

/-! # The two singleton rows in the restricted comparison -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Generic Parameter Parameter.GlobalGL Data MokComponents
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global Coefficient
open Langlands.Global Langlands.Global.AdelicFunctoriality
open TwistedBalance CriticalBalance EllipticFamilies
open Langlands.GroupScheme

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ t l z y M d₁ a₁ b₁ c₁ y₁ n₁ g₁

/-- Common data on the plane (first) and connected companion (second).
The critical packet and the inducing conditions always belong to the plane. -/
def SingletonSources
  (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0}) (σ : SigmaStatement)
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{B}} {n : ℕ} {Z : HeckeStage F} {Idx : Type M}
    {H : HeckeSystem Z Idx} {D : HeckeParameter Z K A n} {C' : ℝ → H.Classes}
    {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (φ : LinearParameters A n)
    (e v : J.simple)
    {R : Type V₁} [Group R] {Rv : Type V₁} [Group Rv]
    {ψ : ParameterImage (datumLGroup (J.datum e.val)) R}
    {ψv : ParameterImage (datumLGroup (J.datum v.val)) Rv} {p pv : FinitePlace F} {q : Place F}
    (X : ComponentForms ψ (H.Y e.val).D (J.σ e.val) p)
    (Xv : ComponentForms ψv (H.Y v.val).D (J.σ v.val) pv)
    (Q : CriticalPlace.{U₁,V₁,t,l,z,y} X q)
    (unitary : Prop) : Prop :=
    Q.packet.Spectrum ∧ Q.packet.RelativeLabels ∧
    ∃ (Ac : Coefficient.GlobalData F (J.datum e.val))
      (Av : Coefficient.GlobalData F (J.datum v.val)),
    StandardModel.SimpleTwist Ac ∧ StandardModel.SimpleTwist Av ∧ InnerLifts ψ ∧ InnerLifts ψv ∧
    Nonempty (RankOneBlock Xv.barred.group) ∧ neutral ψv.centralizer = ψv.centralizer ∧
    ∃ (M₀ : ∀ g : J.simple, J.system.Test g.val →ₗ[ℂ] ℂ),
    e.val ≠ v.val ∧ Balanced J φ M₀ ∧ ClassicalComparison J φ M₀ hs ha σ e Ac X ∧
    ClassicalComparison J φ M₀ hs ha σ v Av Xv ∧ Away J φ M₀ {e.val, v.val} ∧
    let t₀ := D.t φ
    let c₀ := D.c φ
    ∃ (res : J.Resolutions) (U₀ : Finset J.simple) (cov : FamilyTraces.Covers J t₀ c₀ U₀),
    (unitary → ∀ b ∈ U₀, H.iota b.val = 1 / 2) ∧
    H.Admissible ∧ H.SymmetricTransfer J.σ ∧ J.system.Lifts e.val ∧ J.system.Lifts v.val ∧
    res.SpectralBounds t₀ c₀ ∧ (∀ b, (H.Y b).D.X = ⊥) ∧
    (∀ b : J.simple, (J.stage b).D.Covers (H.M b.val).T.transfer.val t₀ c₀) ∧
    let Y := CriticalPlace.atMember hs ha J.system e.val Q (fun _ => 1)
    FamilySystem.AtPlace.Inducing.{U₁,M,0,0,0,0,t,l,z,y,y₁,n₁,g₁} Y ∧
    ∃ (U : CompanionAction.{0} (J.volume v.val) ((H.Y v.val).D.symmetric (J.σ v.val)))
      (Bv : U.Decomposition.{0,M}), IsConnectedReductive (H.Y v.val).G ∧ U.induction.PreservesInner ∧
    (∀ f g, U.levi ((H.Y v.val).D.prodAt (J.σ v.val) (.inr pv) Xv.split f g) =
      Xv.endoHere 1 f * Xv.endoAway 1 g) ∧
    (∀ f g, U.twisted ((H.Y v.val).D.prodAt (J.σ v.val) (.inr pv) Xv.split f g) =
      Xv.opHere 1 f * Xv.opAway 1 g) ∧
    (∀ he : Function.Surjective (J.system.member e.val), ∃ π : J.Models t₀ c₀,
      let T := FamilyTraces.expansion J t₀ c₀ U₀ hs ha e.val he X cov π
      FamilyCompanion.FiniteRange T v.val U ∧
      ∀ πv : FamilyCompanion.Models T v.val U Bv, FamilyCompanion.OnSummands T v.val U Bv πv →
      FamilyTraces.FactorPlaces.{M,U₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁} H J.datum J.ell J.σ Y
        (FamilyCompanion.expansion T v.val U hs Xv 1 Bv πv))

set_option maxHeartbeats 2400000 in
/-- The selected row can be either member of the same comparison. The
auxiliary plane in the second case has its own signs and determinant map. -/
def CriticalSingletonStatement : Prop :=
  CriticalFamilyLemmas.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
    U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁} →
  CriticalDoubleStatement.{B,I,U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁} →
  CriticalLabelsStatement.{I} → DoubledFamiliesStatement.{B,M,U₁,V₁,t,l,z} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0}) (σ : SigmaStatement)
    {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple),
    P.B.Presents P.x → ((E.regime = .regular ∧ Fintype.card E.index = 1) ∨ E.Single) →
  ∀ {Z : HeckeStage E.setting.K} {Idx : Type M} {H : HeckeSystem Z Idx}
    {D : HeckeParameter Z E.setting.E E.setting.C E.setting.N} {C' : ℝ → H.Classes}
    {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (e : J.simple)
    {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group) (A : E.Realization J e ξ),
    let φ := E.linear assembled deg
    ∃ (T : A.Selection) (j : E.D.A),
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
        ((E.regime = .regular →
        ∃ Q : CriticalPlace.{U₁,V₁,t,l,z,y} X q,
          Q.op = R.operatorForms j' C ∧ Q.endo = R.endoscopicForms j' C ∧
          (∀ x f, (Q.op x).atPlaceForm D₀.hecke D₀.symm f = Q.packet.op (Q.loc x) f ∧
            (Q.endo x).atPlaceForm D₀.hecke D₀.symm f = Q.packet.endo (Q.loc x) f) ∧
          Nonempty (KernelCoordinates (E.setting.diagram A.p) (T.τ j') Q T.det) ∧
          ∃ (v : J.simple) (Rv : Type V₁) (_gv : Group Rv)
            (ψv : ParameterImage (datumLGroup (J.datum v.val)) Rv) (pv : FinitePlace E.setting.K)
            (Xv : ComponentForms ψv (H.Y v.val).D (J.σ v.val) pv), ψv.Generic ∧
            SingletonSources.{B,U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁}
              hs ha σ J φ e v X Xv Q (E.L.series = .mok)) ∧
        (E.Single →
          ∃ (a : J.simple) (Ra : Type V₁) (_ga : Group Ra)
            (ψa : ParameterImage (datumLGroup (J.datum a.val)) Ra) (pa : FinitePlace E.setting.K)
            (Xa : ComponentForms ψa (H.Y a.val).D (J.σ a.val) pa)
            (qa : Place E.setting.K) (Q : CriticalPlace.{U₁,V₁,t,l,z,y} Xa qa)
            (J₀ : Type I) (_fin : Fintype J₀) (S₀ : Signs J₀) (d₀ : Determinants S₀ ψa) (i : J₀),
            (∀ j, j = i) ∧ S₀.Pattern .regular ∧ (S₀.special = true → Even (S₀.dim i)) ∧
            Nonempty (PlaneBlocks S₀ ψa) ∧ Nonempty (Rotations d₀) ∧ Q.KernelCondition d₀ ∧
            Q.Realizes ∧ ψa.Generic ∧ (E.L.series = .mok → S₀.special = false) ∧
            SingletonSources.{B,U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁}
              hs ha σ J φ a e Xa X Q (E.L.series = .mok)))) →
      D₀.Produces.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,M,t,l,z,U₁,V₁} hs ha)

end Langlands.Endoscopy.Tempered
