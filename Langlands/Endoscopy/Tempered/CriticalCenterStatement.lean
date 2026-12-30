import Langlands.Endoscopy.Tempered.CriticalRealizationStatement
import Langlands.Stabilization.StandardModel.RankOneCover

/-! # Finite centre on the critical multiplicity spaces -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Generic Parameter Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global Coefficient
open Langlands.Global Langlands.Global.AdelicFunctoriality

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n U₁ V₁ M

/-- The unbarred multiplicity spaces at the global parameter. In the exceptional
cases the same central cover will also be used after the scalar quotient. -/
structure CriticalRow.Blocks {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    {W₀ : Type U₁} [Group W₀] {L : MatrixLGroup W₀} {R₀ : Type V₁} [Group R₀]
    (ψ : ParameterImage L R₀) where
  regular : E.regime = .regular → PlaneBlocks E.L.signs ψ
  exceptional : E.regime ≠ .regular → Determinants E.L.signs ψ
  cover : E.regime ≠ .regular → RankOneCover ψ.centralizer

/-- The simultaneous reflection comes from the given local word. The conclusion
concerns the full centralizer before dividing by fixed central elements. -/
def CriticalCenterStatement : Prop :=
  ∀ {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P),
    P.B.Presents P.x →
  ∀ {W₀ : Type U₁} [Group W₀] {L : MatrixLGroup W₀} {R₀ : Type V₁} [Group R₀]
    (ψ : ParameterImage L R₀) (C : E.Blocks ψ),
    Finite (Subgroup.center ψ.centralizer) ∧
    ∀ (h₀ : E.regime ≠ .regular) (A : Barred ψ.centralizer (fixedG L.untwisted)),
      ∃ D : RankOneBlock A.group,
        (∀ x, D.cover x = (A.proj ((C.cover h₀).map x)).val) ∧
        (D.e = 2 ↔ ((C.cover h₀).map (-1)).val ∈ fixedG L.untwisted)

/-- Insert the finite centre obtained from the blocks into the realization
at the simple datum, retaining the given Hecke tests and global lift. -/
def CriticalRow.Realization.ofBlocks
    (hc : CriticalCenterStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,U₁,V₁})
    {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (pres : P.B.Presents P.x)
    {Z : HeckeStage E.setting.K} {Idx : Type M} {H : HeckeSystem Z Idx}
    {D : HeckeParameter Z E.setting.E E.setting.C E.setting.N} {C' : ℝ → H.Classes}
    {W₀ : Type U₁} [Group W₀] [TopologicalSpace W₀]
    {N : TwistedMatrixLGroup W₀} {a₀ : W₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (e : J.simple)
    {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group)
    (C : E.Blocks (genericImage (datumLGroup (J.datum e.val)) ξ))
    (p : E.setting.Lift) (seed : E.setting.standard p = E.setting.seed)
    (centralizer : E.setting.centralizer p ≃*
      (genericImage (datumLGroup (J.datum e.val)) ξ).centralizer)
    (reductive : Reductive (genericImage (datumLGroup (J.datum e.val)) ξ).centralizer)
    (adjoint : (genericImage (datumLGroup (J.datum e.val)) ξ).AdjointBasis)
    (roots : RootNumbers adjoint E.setting.K)
    (places : PurePlaces E.D (H.Y e.val).G E.places.u₀)
    (admissible : places.Admissible (H.Y e.val).D (J.σ e.val))
    (separated : (H.Y e.val).D.Separated (.inr E.places.u₀))
    (infinity : ∀ v, (H.Y e.val).D.Separated (.inl v))
    (compact : Langlands.CompactIwasawa.IsMaximalCompact (H.Y e.val).D.K) :
    E.Realization J e ξ where
  p := p
  seed := seed
  centralizer := centralizer
  finite := (hc E pres _ C).1
  reductive := reductive
  regular := C.regular
  exceptional := C.exceptional
  adjoint := adjoint
  roots := roots
  places := places
  admissible := admissible
  separated := separated
  infinity := infinity
  compact := compact

end Langlands.Endoscopy.Tempered
