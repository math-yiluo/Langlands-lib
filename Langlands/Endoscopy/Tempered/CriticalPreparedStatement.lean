import Langlands.Endoscopy.Tempered.CriticalTraceStatement
import Langlands.Endoscopy.Tempered.CriticalProductionStatement

/-! # Source data for the three cases of the restricted comparison -/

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

/-- The two ordinary regroupings at the plane and companion, with a
single set of predictions implicit in the tests. -/
def CriticalTrace.Pair
  (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0})
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{B}} {n : ℕ} {Z : HeckeStage F} {Idx : Type}
    {H : HeckeSystem Z Idx} {D : HeckeParameter Z K A n} {C' : ℝ → H.Classes}
    {V₀ : Type} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (φ : LinearParameters A n)
    (tests : Criteria.{B,V₁} J)
    (e v : J.simple)
    {R : Type V₁} [Group R] {Rv : Type V₁} [Group Rv]
    {ψ : ParameterImage (datumLGroup (J.datum e.val)) R}
    {ψv : ParameterImage (datumLGroup (J.datum v.val)) Rv} {p pv : FinitePlace F} {q : Place F}
    (X : ComponentForms ψ (H.Y e.val).D (J.σ e.val) p)
    (Xv : ComponentForms ψv (H.Y v.val).D (J.σ v.val) pv)
    (Q : CriticalPlace.{0,V₁,t,l,z,y} X q)
    (unitary : Prop) : Prop :=
    Q.packet.Spectrum ∧ Q.packet.RelativeLabels ∧
    ∃ (Ac : Coefficient.GlobalData F (J.datum e.val))
      (Av : Coefficient.GlobalData F (J.datum v.val)),
    StandardModel.SimpleTwist Ac ∧ StandardModel.SimpleTwist Av ∧ InnerLifts ψ ∧ InnerLifts ψv ∧
    Nonempty (RankOneBlock Xv.barred.group) ∧ neutral ψv.centralizer = ψv.centralizer ∧
    e.val ≠ v.val ∧ tests.regroup e X ∧ tests.regroup v Xv ∧
    (∀ j : J.simple, j.val ∉ ({e.val, v.val} : Finset Idx) → tests.other j) ∧
    CriticalTrace.Block.{B,b₂,z₂} J e ∧ CriticalTrace.Block.{B,b₂,z₂} J v ∧
    let t₀ := D.t φ
    let c₀ := D.c φ
    ∃ (U₀ : Finset J.simple) (cov : FamilyTraces.Covers J t₀ c₀ U₀),
    (unitary → ∀ b ∈ U₀, CriticalTrace.Half J b) ∧
    let Y := CriticalPlace.atMember hs ha J.system e.val Q (fun _ => 1)
    FamilySystem.AtPlace.Inducing.{0,0,0,0,0,0,t,l,z,y,y₁,n₁,g₁} Y ∧
    ∃ (U : CompanionAction.{0} (J.volume v.val) ((H.Y v.val).D.symmetric (J.σ v.val)))
      (Bv : U.Decomposition.{0,0}), IsConnectedReductive (H.Y v.val).G ∧ U.induction.PreservesInner ∧
    (∀ f g, U.levi ((H.Y v.val).D.prodAt (J.σ v.val) (.inr pv) Xv.split f g) =
      Xv.endoHere 1 f * Xv.endoAway 1 g) ∧
    (∀ f g, U.twisted ((H.Y v.val).D.prodAt (J.σ v.val) (.inr pv) Xv.split f g) =
      Xv.opHere 1 f * Xv.opAway 1 g) ∧
    (∀ he : Function.Surjective (J.system.member e.val), ∃ π : J.Models t₀ c₀,
      let T := FamilyTraces.expansion J t₀ c₀ U₀ hs ha e.val he X cov π
      FamilyCompanion.FiniteRange T v.val U ∧
      ∀ πv : FamilyCompanion.Models T v.val U Bv, FamilyCompanion.OnSummands T v.val U Bv πv →
      FamilyTraces.FactorPlaces.{0,0,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁} H J.datum J.ell J.σ Y
        (FamilyCompanion.expansion T v.val U hs Xv 1 Bv πv))

/-- Local and geometric hypotheses at one realization. Each condition on
`tests` is evaluated at the ordinary expansion used for the twisted input. -/
def CriticalRow.Branches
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
    (E.regime = .regular → 2 ≤ Fintype.card E.index →
      ∃ Ac : Coefficient.GlobalData E.setting.K (J.datum e.val), StandardModel.SimpleTwist Ac ∧
      CriticalTrace.Block.{B,b₂,z₂} J e ∧
      (∀ j : J.simple, j.val ∉ ({e.val} : Finset Idx) → tests.other j) ∧
      ∃ (U₀ : Finset J.simple) (cov : FamilyTraces.Covers J t₀ c₀ U₀),
      (E.L.series = .mok → Subsingleton (J.datum e.val).Out ∧ ∀ b ∈ U₀, CriticalTrace.Half J b) ∧
      ∀ (T : A.Selection) (he : Function.Surjective (J.system.member e.val)) (j : E.D.A),
      T.τ j ∈ E.setting.V →
      ∃ j', (j' = j ∨ E.L.series = .mok) ∧ T.τ j' ∈ E.setting.V ∧
      let D₀ := T.data σ.2.1 j'
      let ψ := D₀.ψ
      let q := A.places.loc (.inl (.inr j'))
      (E.setting.diagram A.p).KernelTest (T.τ j') → D₀.hecke.Splits D₀.symm q →
      (∀ (ρ : E.L.signs.raw →+ Additive ψ.Components) (α : E.A.S ≃ ψ.Components),
        ReadsDeterminants T.det ρ → (∀ t, α (E.A.project t) = (ρ t).toMul) →
        ∃ R : A.places.LocalForms ψ (fun i => α i.val),
        ∀ (X : ComponentForms ψ D₀.hecke D₀.symm E.places.u₀) (C : ψ.Components → A.places.Joint j'),
          X.barred = D₀.barred → X.adjoint = A.adjoint → HEq X.roots A.roots →
          X.Identities hs ha → R.Separated j' C X → R.Products A.admissible X →
          tests.regroup e X ∧
          ∃ Q : CriticalPlace.{0,V₁,t,l,z,y} X q,
            Q.op = R.operatorForms j' C ∧ Q.endo = R.endoscopicForms j' C ∧
            (∀ x f, (Q.op x).atPlaceForm D₀.hecke D₀.symm f = Q.packet.op (Q.loc x) f ∧
              (Q.endo x).atPlaceForm D₀.hecke D₀.symm f = Q.packet.endo (Q.loc x) f) ∧
            Q.packet.Spectrum ∧ Q.packet.RelativeLabels ∧
            Nonempty (KernelCoordinates (E.setting.diagram A.p) (T.τ j') Q T.det) ∧
            let Y := CriticalPlace.atMember hs ha J.system e.val Q (fun _ => 1)
            FamilySystem.AtPlace.Inducing.{0,0,0,0,0,0,t,l,z,y,y₁,n₁,g₁} Y ∧
            ∃ π : J.Models t₀ c₀, FamilyTraces.FactorPlaces.{0,0,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁}
              H J.datum J.ell J.σ Y (FamilyTraces.expansion J t₀ c₀ U₀ hs ha e.val he X cov π))) ∧
    (((E.regime = .regular ∧ Fintype.card E.index = 1) ∨ E.Single) →
      P.B.Presents P.x ∧ ∀ (T : A.Selection) (j : E.D.A), T.τ j ∈ E.setting.V →
      ∃ j', (j' = j ∨ E.L.series = .mok) ∧ T.τ j' ∈ E.setting.V ∧
      let D₀ := T.data σ.2.1 j'
      let ψ := D₀.ψ
      let q := A.places.loc (.inl (.inr j'))
      (E.setting.diagram A.p).KernelTest (T.τ j') → D₀.hecke.Splits D₀.symm q →
      (∀ (ρ : E.L.signs.raw →+ Additive ψ.Components) (α : E.A.S ≃ ψ.Components),
        ReadsDeterminants T.det ρ → (∀ t, α (E.A.project t) = (ρ t).toMul) →
        ∃ R : A.places.LocalForms ψ (fun i => α i.val),
        ∀ (X : ComponentForms ψ D₀.hecke D₀.symm E.places.u₀) (C : ψ.Components → A.places.Joint j'),
          X.barred = D₀.barred → X.adjoint = A.adjoint → HEq X.roots A.roots →
          X.Identities hs ha → R.Separated j' C X → R.Products A.admissible X →
          ((E.regime = .regular →
          ∃ Q : CriticalPlace.{0,V₁,t,l,z,y} X q,
            Q.op = R.operatorForms j' C ∧ Q.endo = R.endoscopicForms j' C ∧
            (∀ x f, (Q.op x).atPlaceForm D₀.hecke D₀.symm f = Q.packet.op (Q.loc x) f ∧
              (Q.endo x).atPlaceForm D₀.hecke D₀.symm f = Q.packet.endo (Q.loc x) f) ∧
            Nonempty (KernelCoordinates (E.setting.diagram A.p) (T.τ j') Q T.det) ∧
            ∃ (v : J.simple) (Rv : Type V₁) (_gv : Group Rv)
              (ψv : ParameterImage (datumLGroup (J.datum v.val)) Rv) (pv : FinitePlace E.setting.K)
              (Xv : ComponentForms ψv (H.Y v.val).D (J.σ v.val) pv), ψv.Generic ∧
              CriticalTrace.Pair.{B,V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁,b₂,z₂}
                hs ha J φ tests e v X Xv Q (E.L.series = .mok)) ∧
          (E.Single →
            ∃ (a : J.simple) (Ra : Type V₁) (_ga : Group Ra)
              (ψa : ParameterImage (datumLGroup (J.datum a.val)) Ra) (pa : FinitePlace E.setting.K)
              (Xa : ComponentForms ψa (H.Y a.val).D (J.σ a.val) pa)
              (qa : Place E.setting.K) (Q : CriticalPlace.{0,V₁,t,l,z,y} Xa qa)
              (J₀ : Type I) (_fin : Fintype J₀) (S₀ : Signs J₀) (d₀ : Determinants S₀ ψa) (i : J₀),
              (∀ j, j = i) ∧ S₀.Pattern .regular ∧ (S₀.special = true → Even (S₀.dim i)) ∧
              Nonempty (PlaneBlocks S₀ ψa) ∧ Nonempty (Rotations d₀) ∧ Q.KernelCondition d₀ ∧
              Q.Realizes ∧ ψa.Generic ∧ (E.L.series = .mok → S₀.special = false) ∧
              CriticalTrace.Pair.{B,V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁,b₂,z₂}
                hs ha J φ tests a e Xa X Q (E.L.series = .mok))))) ∧
    (E.regime ≠ .regular → ¬ E.Single →
      ∃ (sel : A.Selection) (j : E.D.A) (D₀ : Coefficient.GlobalData E.setting.K (J.datum e.val)),
      let G := sel.data σ.2.1 j
      let ψ := G.ψ
      StandardModel.SimpleTwist D₀ ∧ CriticalTrace.Block.{B,b₂,z₂} J e ∧
      (∀ j : J.simple, j.val ∉ ({e.val} : Finset Idx) → tests.other j) ∧
      ∃ (U₀ : Finset J.simple)
        (cov : FamilyTraces.Covers J t₀ c₀ U₀),
        e ∈ U₀ ∧ (E.L.series = .mok → Subsingleton (J.datum e.val).Out) ∧
        ∀ (he : Function.Surjective (J.system.member e.val)) (π : J.Models t₀ c₀),
        (∀ (ρ : E.L.signs.raw →+ Additive ψ.Components) (α : E.A.S ≃ ψ.Components),
          ReadsDeterminants sel.det ρ → (∀ t, α (E.A.project t) = (ρ t).toMul) →
          ∃ R : A.places.LocalForms ψ (fun i => α i.val),
          ∀ (X : ComponentForms ψ G.hecke G.symm E.places.u₀) (C : ψ.Components → A.places.Joint j),
          X.barred = G.barred → X.adjoint = A.adjoint → HEq X.roots A.roots →
          X.Identities hs ha → R.Separated j C X → R.Products A.admissible X →
          tests.regroup e X ∧ Nonempty (RankOneBlock X.barred.group) ∧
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
              (ExceptionalExpansion.expansion G₀ e.val P₀ T B₀ c hn π').positive)))

/-- Apply the simultaneous comparisons only in the cases specified by
the regime of the row and the number of blocks. -/
def CriticalPreparedStatement : Prop :=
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
    Ready.{B,V₁,b₂,z₂} J hs ha σ (E.linear assembled deg) M₀ tests →
    E.Branches.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁,b₂,z₂} hs ha σ assembled deg J e ξ A tests →
    E.Supply.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      0,V₁,t,l,z,y,0,d₁,a₁,b₁,c₁,y₁,n₁,g₁} hs ha σ assembled deg

end Langlands.Endoscopy.Tempered
