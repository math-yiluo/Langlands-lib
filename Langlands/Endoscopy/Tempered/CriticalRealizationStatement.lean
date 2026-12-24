import Langlands.Endoscopy.Tempered.CriticalSpectralStatement
import Langlands.Stabilization.StandardModel.BarredWeights
import Langlands.Stabilization.Global.InfiniteSlices

/-! # Realizing the global parameter and test spaces of a critical row -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Generic Parameter Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global Coefficient
open Langlands.Global Langlands.Global.AdelicFunctoriality

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ t l z y M

namespace CriticalRow

/-- Extend a global homomorphism to the Arthur factor by the trivial action. -/
def genericImage {W₀ : Type U₁} [Group W₀] (L : MatrixLGroup W₀)
    {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* L.group) : ParameterImage L R₀ where
  projection := (MonoidHom.snd _ _).comp (L.group.subtype.comp ξ)
  matrix := ((MonoidHom.fst _ _).comp (L.group.subtype.comp ξ)).comp (MonoidHom.fst _ _)
  overWeil x := (ξ x.1).property

variable {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    {Z : HeckeStage E.setting.K} {Idx : Type M} {H : HeckeSystem Z Idx}
    {D : HeckeParameter Z E.setting.E E.setting.C E.setting.N} {C' : ℝ → H.Classes}
    {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (e : J.simple)
    {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group)

/-- The global lift and local source identifications before taking component
quotients. The centre condition is imposed on the matrix centralizer. -/
structure Realization where
  p : E.setting.Lift
  seed : E.setting.standard p = E.setting.seed
  centralizer : E.setting.centralizer p ≃* (genericImage (datumLGroup (J.datum e.val)) ξ).centralizer
  finite : Finite (Subgroup.center (genericImage (datumLGroup (J.datum e.val)) ξ).centralizer)
  reductive : Reductive (genericImage (datumLGroup (J.datum e.val)) ξ).centralizer
  regular : E.regime = .regular →
    PlaneBlocks E.L.signs (genericImage (datumLGroup (J.datum e.val)) ξ)
  exceptional : E.regime ≠ .regular →
    Determinants E.L.signs (genericImage (datumLGroup (J.datum e.val)) ξ)
  adjoint : (genericImage (datumLGroup (J.datum e.val)) ξ).AdjointBasis
  roots : RootNumbers adjoint E.setting.K
  places : PurePlaces E.D (H.Y e.val).G E.places.u₀
  admissible : places.Admissible (H.Y e.val).D (J.σ e.val)
  separated : (H.Y e.val).D.Separated (.inr E.places.u₀)
  infinity : ∀ v, (H.Y e.val).D.Separated (.inl v)
  compact : Langlands.CompactIwasawa.IsMaximalCompact (H.Y e.val).D.K

namespace Realization
variable {E J e ξ} (A : E.Realization J e ξ)

/-- The additional choices used by the global component forms. The same
component homomorphism works with every archimedean index. -/
structure Selection where
  det : Determinants E.L.signs (genericImage (datumLGroup (J.datum e.val)) ξ)
  regular : E.regime = .regular → Finite (genericImage (datumLGroup (J.datum e.val)) ξ).scalars ∧
    Nonempty (Rotations det)
  abelian : (genericImage (datumLGroup (J.datum e.val)) ξ).FiniteAbelian
  split : (H.Y e.val).D.Splits (J.σ e.val) (.inr E.places.u₀)
  τ : E.D.A ≃ NumberField.InfinitePlace E.setting.K
  arch : ∀ j, A.places.loc (.inl (.inr j)) = .inl (τ j)

variable {A}

/-- Use the original group scheme, Hecke symmetries and adjoint data.
Only the barred group depends on the central quotient construction. -/
def Selection.data (T : A.Selection) (q : CentralQuotientRealizations) (j : E.D.A) :
    E.GlobalData.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,U₁,V₁} where
  weil := V₀
  dual := datumLGroup (J.datum e.val)
  domain := R₀
  ψ := genericImage (datumLGroup (J.datum e.val)) ξ
  det := T.det
  abelian := T.abelian
  generic _ _ := by
    change (ξ 1).val.1 = 1
    rw [map_one]
    rfl
  rotations _ := T.regular
  barred := ParameterImage.barred _ A.reductive q
  adjoint := A.adjoint
  roots := A.roots
  scheme := (H.Y e.val).G
  hecke := (H.Y e.val).D
  symm := J.σ e.val
  split := T.split
  places := A.places
  admissible := A.admissible
  τ := T.τ
  arch := T.arch
  j := j

end Realization
end CriticalRow

/-- Construct the global data, with the archimedean splitting at every
index and the kernel test at a selected one, or throughout the tested
set for a unitary row. Genericity holds for both series. -/
def CriticalRealizationStatement : Prop :=
  CriticalKernelStatement.{u,v,w,i,g,r,o,a,I,B,O,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,U₁,V₁,t,l,z,y} →
  PlaneBlocksStatement.{U₁,V₁,I} → ComponentFormsStatement.{U₁,V₁,I} →
  ParameterImageStatement.{U₁,V₁,I} → ComponentSignsStatement.{U₁,V₁,I} →
  FiniteSlicesStatement → InfiniteSlicesStatement → PlaceTestsStatement →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0}) (σ : SigmaStatement)
    {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P),
    P.CriticalDegree E.setting E.simple →
  ∀ {Z : HeckeStage E.setting.K} {Idx : Type M} {H : HeckeSystem Z Idx}
    {D : HeckeParameter Z E.setting.E E.setting.C E.setting.N} {C' : ℝ → H.Classes}
    {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (e : J.simple)
    {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group) (A : E.Realization J e ξ),
    Finite (Subgroup.center (E.setting.centralizer A.p)) ∧
    ∃ T : A.Selection,
      (∀ j, let D₀ := T.data σ.2.1 j
        D₀.ψ.Generic ∧ D₀.hecke.Splits D₀.symm (D₀.places.loc (.inl (.inr j))) ∧
        ∀ X : ComponentForms D₀.ψ D₀.hecke D₀.symm E.places.u₀, X.Identities hs ha) ∧
      ∃ j, T.τ j ∈ E.setting.V ∧ ∀ j', (j' = j ∨ E.L.series = .mok) → T.τ j' ∈ E.setting.V →
        let D₀ := T.data σ.2.1 j'
        (E.setting.diagram A.p).KernelTest (T.τ j') ∧
        ∀ {X : ComponentForms D₀.ψ D₀.hecke D₀.symm E.places.u₀}
          (Q : CriticalPlace.{U₁,V₁,t,l,z,y} X (D₀.places.loc (.inl (.inr j')))),
          KernelCoordinates (E.setting.diagram A.p) (T.τ j') Q D₀.det → Q.KernelCondition D₀.det

end Langlands.Endoscopy.Tempered
