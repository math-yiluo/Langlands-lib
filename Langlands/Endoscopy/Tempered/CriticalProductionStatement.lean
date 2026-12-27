import Langlands.Endoscopy.Tempered.CriticalSingletonStatement
import Langlands.Endoscopy.Tempered.CriticalExceptionalStatement

/-! # Producing the global data of every supplied critical row -/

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
universe U₁ V₁ t l z y M d₁ a₁ b₁ c₁ y₁ n₁ g₁
open MokComponents Coefficient TwistedBalance CriticalBalance EllipticFamilies
open FamilyCompanion ExceptionalExpansion
open Langlands.Archimedean
open Langlands.Endoscopy.Classification
open scoped NumberField

/-- The three row implications and their earlier family lemmas. -/
structure CriticalComparisonLemmas : Prop where
  family : CriticalFamilyLemmas.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
    U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁}
  regular : CriticalRegularStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
    U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁}
  singleton : CriticalSingletonStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
    U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁}
  double : CriticalDoubleStatement.{B,I,U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁}
  exceptional : CriticalExceptionalStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
    U₁,V₁,t,l,z,M,d₁,a₁,b₁,c₁,y₁}
  spectral : CriticalSpectralStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
    U₁,V₁,t,l,z,y,M,U₁}
  labels : CriticalLabelsStatement.{I}
  doubled : DoubledFamiliesStatement.{B,M,U₁,V₁,t,l,z}
  expansion : ExceptionalExpansionStatement.{U₁,V₁,U₁,M,0,M,M,0,M,M}
  levi : ExceptionalLeviStatement.{M,M,0}
  rankOne : ExceptionalFamiliesStatement.{B,M,U₁,V₁,M}
  blocks : HeckeProductBlocksStatement.{U₁,M,0,M,0,d₁,a₁,b₁,c₁,y₁}

set_option maxHeartbeats 4000000 in
/-- A simple family at the assembled seed and the row-specific local and
spectral inputs to the earlier comparisons. -/
def CriticalRow.Supply
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0}) (σ : SigmaStatement)
    {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple) : Prop :=
    ∃ (Z : HeckeStage E.setting.K) (Idx : Type M) (H : HeckeSystem Z Idx)
      (D : HeckeParameter Z E.setting.E E.setting.C E.setting.N) (C' : ℝ → H.Classes)
      (V₀ : Type U₁) (_gv : Group V₀) (_tv : TopologicalSpace V₀)
      (N : TwistedMatrixLGroup V₀) (a₀ : V₀ → ComplexGL N.n)
      (J : H.SimpleFamily D C' N a₀) (e : J.simple)
      (R₀ : Type V₁) (_gr : Group R₀) (ξ : R₀ →* (J.datum e.val).group) (A : E.Realization J e ξ),
    let φ := E.linear assembled deg
    let t₀ := D.t φ
    let c₀ := D.c φ
    (E.regime = .regular → 2 ≤ Fintype.card E.index →
      ∃ Ac : Coefficient.GlobalData E.setting.K (J.datum e.val), StandardModel.SimpleTwist Ac ∧
      ∃ (res : J.Resolutions) (U₀ : Finset J.simple) (cov : FamilyTraces.Covers J t₀ c₀ U₀),
      H.Admissible ∧ H.SymmetricTransfer J.σ ∧ J.system.Lifts e.val ∧ res.SpectralBounds t₀ c₀ ∧
      (∀ b, (H.Y b).D.X = ⊥) ∧
      (∀ b : J.simple, (J.stage b).D.Covers (H.M b.val).T.transfer.val t₀ c₀) ∧
      (E.L.series = .mok → Subsingleton (J.datum e.val).Out ∧ ∀ b ∈ U₀, H.iota b.val = 1 / 2) ∧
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
                hs ha σ J φ a e Xa X Q (E.L.series = .mok))))) ∧
    (E.regime ≠ .regular → ¬ E.Single →
      ∃ (sel : A.Selection) (j : E.D.A) (D₀ : Coefficient.GlobalData E.setting.K (J.datum e.val)),
      let G := sel.data σ.2.1 j
      let ψ := G.ψ
      ∃ (res : J.Resolutions) (U₀ : Finset J.simple)
        (cov : FamilyTraces.Covers J t₀ c₀ U₀),
        H.Admissible ∧ H.SymmetricTransfer J.σ ∧ J.system.Lifts e.val ∧
        res.SpectralBounds t₀ c₀ ∧
        e ∈ U₀ ∧ (E.L.series = .mok → Subsingleton (J.datum e.val).Out) ∧
        ∀ (he : Function.Surjective (J.system.member e.val)) (π : J.Models t₀ c₀),
        (∀ (ρ : E.L.signs.raw →+ Additive ψ.Components) (α : E.A.S ≃ ψ.Components),
          ReadsDeterminants sel.det ρ → (∀ t, α (E.A.project t) = (ρ t).toMul) →
          ∃ R : A.places.LocalForms ψ (fun i => α i.val),
          ∀ (X : ComponentForms ψ G.hecke G.symm E.places.u₀) (C : ψ.Components → A.places.Joint j),
          X.barred = G.barred → X.adjoint = A.adjoint → HEq X.roots A.roots →
          X.Identities hs ha → R.Separated j C X → R.Products A.admissible X →
          ∃ M₀, Balanced J φ M₀ ∧ ClassicalComparison J φ M₀ hs ha σ e D₀ X ∧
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
              (ExceptionalExpansion.expansion G₀ e.val P₀ T B₀ c hn π').positive)))

namespace CriticalDomain
variable {F : Type u} [Group F] [TopologicalSpace F] {L : LocalSystem.{u,v,w,i,g,r,o,a} F}
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} L)

/-- Inputs on the matched rows with access to strictly smaller conclusions. -/
def Supplied (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0})
    (σ : SigmaStatement) (spectral : Index (Quadratic F) → Prop) (N : ℕ) : Prop :=
  ∀ (H : Index (Quadratic F)), H.degree = N →
  ∀ (P : CriticalSite L H) (E : P.Row), 𝒜 P E →
  ∀ (assembled : E.simple.Assembled), E.places.FiniteTests → Spectrum.Tests (P := E.setting) →
  ∀ (deg : P.place.CriticalDegree E.setting E.simple), P.Lower spectral →
    E.Supply.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁} hs ha σ assembled deg

end CriticalDomain

/-- From individual family inputs to both comparisons on the actual forms. -/
def CriticalProductionStatement : Prop :=
  CriticalComparisonLemmas.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
    U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0}) (σ : SigmaStatement)
    {F : Type u} [Group F] [TopologicalSpace F] (L : LocalSystem.{u,v,w,i,g,r,o,a} F)
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} L)
    (spectral : Index (Quadratic F) → Prop) (N : ℕ),
    𝒜.Supplied.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁} hs ha σ spectral N →
    𝒜.Production.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,M,t,l,z,U₁,V₁}
      hs ha spectral N

end Langlands.Endoscopy.Tempered
