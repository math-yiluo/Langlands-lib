import Langlands.Endoscopy.Tempered.CriticalStepStatement
import Langlands.Endoscopy.Tempered.CriticalFormsStatement
import Langlands.Stabilization.StandardModel.PureTwoPlace

/-! # Global forms at the places of a restricted row -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Simultaneous MokComponents Generic
open Langlands.Endoscopy.Classification
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open Coefficient StandardModel.ParameterImage Langlands.Stabilization.Global Global.HeckeData
open Langlands.Global NumberField

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n M J Z T Q U₁ V₁

/-- A global term system together with its specified unitary coordinates. -/
abbrev LabelledTerms {κ : Type} (odd : κ → Bool) :=
  Σ C : ComponentTerms.{0,0}, Components odd ≃* C.S

namespace CriticalRow
variable {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)

/-- Pair constructors on the specified component terms. In the regular
multiblock case the two counts are those of the row. -/
def ArthurAt (C : ComponentTerms.{0,0}) : Prop :=
  (E.regime = .regular → 2 ≤ Fintype.card E.index →
    ∃ A : ArthurSummed.EllipticPair.{0,0,M,J,0,0,Z,T,Q},
      A.C = C ∧ A.q = Fintype.card {i // E.L.signs.mult i = 2} ∧ A.r = Fintype.card E.index) ∧
  (E.regime = .regular → Fintype.card E.index = 1 →
    ∃ A : ArthurSummed.DoubledPair.{0,0,0,0,M,J,0,0,Z,T,Q}, A.C = C) ∧
  (E.regime = .symplecticDouble → Fintype.card E.index = 1 →
    ∃ A : ArthurSummed.DoubledPair.{0,0,0,0,M,J,0,0,Z,T,Q}, A.Cv = C) ∧
  ((E.regime = .symplecticDouble ∧ 2 ≤ Fintype.card E.index) ∨
    (E.regime = .orthogonalTriple ∧ 1 ≤ Fintype.card E.index) →
    ∃ A : ArthurSummed.ExceptionalPair.{0,0}, A.C = C)

/-- The global parameter, its determinant map and the local distributions
are tied to the number field and finite place of the row. -/
structure GlobalData where
  weil : Type U₁
  [groupW : Group weil]
  dual : MatrixLGroup weil
  domain : Type V₁
  [groupP : Group domain]
  ψ : ParameterImage dual domain
  det : Determinants E.L.signs ψ
  abelian : ψ.FiniteAbelian
  generic : E.L.series = .arthur → ψ.Generic
  rotations : E.L.series = .arthur → E.regime = .regular →
    Finite ψ.scalars ∧ Nonempty (Rotations det)
  barred : Barred ψ.centralizer (fixedG dual.untwisted)
  adjoint : ψ.AdjointBasis
  roots : RootNumbers adjoint E.setting.K
  scheme : GroupScheme (Spec (CommRingCat.of E.setting.K))
  [affine : IsAffine scheme.X.left]
  hecke : HeckeData E.setting.K scheme
  symm : Symmetries E.setting.K scheme
  split : hecke.Splits symm (.inr E.places.u₀)
  places : PurePlaces E.D scheme E.places.u₀
  admissible : places.Admissible hecke symm
  τ : E.D.A ≃ NumberField.InfinitePlace E.setting.K
  arch : ∀ j, places.loc (.inl (.inr j)) = .inl (τ j)
  j : E.D.A

attribute [instance] GlobalData.groupW GlobalData.groupP GlobalData.affine

namespace GlobalData
variable {E} (D : GlobalData.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,U₁,V₁} E)

/-- For each enumeration, the unitary comparison must use exactly the
labeling of the same parameter obtained from the determinant map. -/
def MokAt (ρ : E.L.signs.raw →+ Additive D.ψ.Components)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0})
    (X : ComponentForms D.ψ D.hecke D.symm E.places.u₀) : Prop :=
  let marked := fun {κ : Type} (odd : κ → Bool) (loc : Components odd ≃* D.ψ.Components) =>
    (⟨X.terms hs ha, loc⟩ : LabelledTerms odd)
  (E.regime = .regular → ∀ q r : ℕ, Fintype.card E.index = r →
    Fintype.card {i // E.L.signs.mult i = 2} = q → 1 ≤ q → q ≤ r → 2 ≤ r →
    ∀ tag : Fin r ≃ E.index, (∀ i, E.L.signs.mult i = 2 ↔ ∃ k, tag k = i ∧ k.val < q) →
    E.L.signs.MokLabels (odd1 q r) tag →
    ∀ loc, ReadsLabels ρ (odd1 q r) tag loc →
    ∃ A : MokSummed.EllipticPair.{0,0,M,J,0,0,Z,T,Q} q r,
      (⟨A.C, A.loc⟩ : LabelledTerms (odd1 q r)) = marked _ loc) ∧
  (E.regime = .regular → Fintype.card E.index = 1 →
    Fintype.card {i // E.L.signs.mult i = 2} = 1 →
    ∀ tag : Fin 1 ≃ E.index, (∀ i, E.L.signs.mult i = 2 ↔ ∃ k, tag k = i ∧ k.val < 1) →
    E.L.signs.MokLabels (odd1 1 1) tag →
    ∀ loc, ReadsLabels ρ (odd1 1 1) tag loc →
    ∃ A : MokSummed.DoubledPair.{0,0,M,J,0,0,Z,T,Q},
      (⟨A.C, A.loc⟩ : LabelledTerms (odd1 1 1)) = marked _ loc) ∧
  (E.regime = .symplecticDouble → Fintype.card E.index = 1 → ∀ tag : Fin 1 ≃ E.index,
    E.L.signs.MokLabels (odd2 1) (fun k => tag k.val) →
    ∀ loc, ReadsLabels ρ (odd2 1) (fun k => tag k.val) loc →
    ∃ A : MokSummed.DoubledPair.{0,0,M,J,0,0,Z,T,Q},
      (⟨A.Cv, A.locV⟩ : LabelledTerms (odd2 1)) = marked _ loc) ∧
  (E.regime = .symplecticDouble → ∀ r, Fintype.card E.index = r → 2 ≤ r →
    ∀ tag : Fin r ≃ E.index, E.L.signs.MokLabels (odd2 r) (fun k => tag k.val) →
    ∀ loc, ReadsLabels ρ (odd2 r) (fun k => tag k.val) loc →
    ∃ A : MokSummed.ExceptionalPair.{0,0} (odd2 r),
      (⟨A.C, A.loc⟩ : LabelledTerms (odd2 r)) = marked _ loc) ∧
  (E.regime = .orthogonalTriple → ∀ r, Fintype.card E.index = r → ∀ hr : 1 ≤ r,
    ∀ tag : Fin r ≃ E.index, E.L.signs.mult (tag ⟨0,hr⟩) = 3 → E.L.signs.MokLabels (odd3 r) tag →
    ∀ loc, ReadsLabels ρ (odd3 r) tag loc →
    ∃ A : MokSummed.ExceptionalPair.{0,0} (odd3 r),
      (⟨A.C, A.loc⟩ : LabelledTerms (odd3 r)) = marked _ loc)

/-- The missing global comparisons on the forms built from the specified
local distributions. No product on the simultaneous test is assumed here. -/
def Produces (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0}) : Prop :=
  ∀ (ρ : E.L.signs.raw →+ Additive D.ψ.Components) (α : E.A.S ≃ D.ψ.Components),
    ReadsDeterminants D.det ρ → (∀ t, α (E.A.project t) = (ρ t).toMul) →
    ∃ R : D.places.LocalForms D.ψ (fun i => α i.val),
    ∀ (X : ComponentForms D.ψ D.hecke D.symm E.places.u₀)
      (C : D.ψ.Components → D.places.Joint D.j),
      X.barred = D.barred → X.adjoint = D.adjoint → HEq X.roots D.roots →
      X.Identities hs ha → R.Separated D.j C X → R.Products D.admissible X →
      (E.L.series = .arthur →
        E.ArthurAt.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q}
          (X.terms hs ha)) ∧
      (E.L.series = .mok →
        D.MokAt.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q,U₁,V₁}
          ρ hs ha X)

end GlobalData
end CriticalRow

namespace CriticalDomain
variable {F : Type u} [Group F] [TopologicalSpace F] {L : LocalSystem.{u,v,w,i,g,r,o,a} F}
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} L)

def Production (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0})
    (spectral : Index (Quadratic F) → Prop) (N : ℕ) : Prop :=
  ∀ (H : Index (Quadratic F)), H.degree = N →
  ∀ (P : CriticalSite L H) (E : P.Row), 𝒜 P E →
    E.simple.Assembled → E.places.FiniteTests → Spectrum.Tests (P := E.setting) →
    P.place.CriticalDegree E.setting E.simple → P.Lower spectral →
    ∃ D : E.GlobalData.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,U₁,V₁},
      D.Produces.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q,U₁,V₁}
        hs ha

end CriticalDomain

/-- Produce the two product formulas on the actual test, using a designated
finite place and an independently accessible archimedean factor. -/
def CriticalGlobalStatement : Prop :=
  CriticalFormsStatement.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,U₁,V₁} →
  CriticalComponentsStatement.{U₁,V₁,I} → ComponentSignsStatement.{U₁,V₁,I} →
  TorusEllipticStatement.{I} → MokSignsStatement.{I,I} →
  PureTwoPlaceStatement.{U₁,V₁,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} →
  PureComponentFormsStatement.{U₁,V₁,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} →
  RestrictedProductFormsStatement.{max s b W,0,0,max x f h s b W Y k R d m n} →
  ComponentFormsStatement.{U₁,V₁,0} → ParameterImageStatement.{U₁,V₁,0} →
  ComponentSignsStatement.{U₁,V₁,0} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0})
    {F : Type u} [Group F] [TopologicalSpace F] (L : LocalSystem.{u,v,w,i,g,r,o,a} F)
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} L)
    (spectral : Index (Quadratic F) → Prop) (N : ℕ),
    𝒜.Production.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q,U₁,V₁}
      hs ha spectral N →
    𝒜.Sources.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q,U₁,V₁}
      spectral N

end Langlands.Endoscopy.Tempered
