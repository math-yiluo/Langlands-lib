import Langlands.Endoscopy.Tempered.CriticalDegreeStatement
import Langlands.Stabilization.StandardModel.CriticalPlace
import Langlands.Stabilization.StandardModel.PureComponentForms

/-! # The archimedean kernel test on a simultaneous family -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Real.RestrictedTrace WeakGlobalization Generic
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global Global.HeckeData
open Langlands.Global

universe u v w i g r o a I B O x c G V f h s b W Y k R d m n U₁ V₁ t l z y

/-- The two component maps commute after passage to the local R-group.
The doubled planes give coordinates on the global torus up to finite fibres. -/
structure KernelCoordinates {Idx : Type I} [Fintype Idx] {S : Signs Idx}
    {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {H : HeckeData F G} {σ : Symmetries F G} {p : FinitePlace F} {q : Place F}
    {W₀ : Type U₁} [Group W₀] {L : MatrixLGroup W₀} {T : Type V₁} [Group T]
    {ψ : ParameterImage L T} {X : ComponentForms ψ H σ p}
    (D : RDiagram.{0,B} (NumberField.InfinitePlace F)) (v : NumberField.InfinitePlace F)
    (A : CriticalPlace.{U₁,V₁,t,l,z,y} X q) (d : Determinants S ψ) where
  global : ψ.Components →* D.globalMap.S
  localR : A.packet.R →* (D.localMap v).R
  commutes : ∀ x, (D.localMap v).project (D.specialize v (global x)) =
    localR (A.packet.image (A.loc x))
  coord : D.T → {i // S.mult i = 2} → ℂˣ
  fibres : ∀ z, {t | coord t = z}.Finite
  invert : ∀ g (j : {i // S.mult i = 2}), (d.det g).toAdd.val j.val = 1 → ∀ t,
    coord (D.act (D.globalMap.project (global (ψ.proj g))) t) j = (coord t j)⁻¹

/-- Identify the archimedean indices, select a place of (c) and transfer
the test to a critical expansion at this index, or at any tested index
in the unitary series. -/
def CriticalKernelStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) {Idx : Type I} [Fintype Idx]
    {L : LocalData Idx P.x.G.Weil} (U : Setting.{0,B}) [CompactSpace (AdeleQuotient U.E)]
    (S : L.Simple U.C) (places : WeakGlobalization.Places.{I,0,B,u,O} U S),
    P.CriticalDegree U S →
  ∀ (p : U.Lift), U.standard p = U.seed → Finite (Subgroup.center (U.centralizer p)) →
  ∀ {J : Type x} {N : Simultaneous.Lifts.{x,c} J} {E : Type f}
    (D : Simultaneous.Family.{x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} N E)
    {G₀ : GroupScheme (Spec (CommRingCat.of U.K))} [IsAffine G₀.X.left]
    (A : PurePlaces D G₀ places.u₀),
    (∃! τ : D.A ≃ NumberField.InfinitePlace U.K, ∀ j, A.loc (.inl (.inr j)) = .inl (τ j)) ∧
    ∀ τ : D.A ≃ NumberField.InfinitePlace U.K, (∀ j, A.loc (.inl (.inr j)) = .inl (τ j)) →
    ∃ j, τ j ∈ U.V ∧ ∀ j', (j' = j ∨ L.series = .mok) → τ j' ∈ U.V →
      (U.diagram p).KernelTest (τ j') ∧
      ∀ {H : HeckeData U.K G₀} {σ : Symmetries U.K G₀}
        {W₀ : Type U₁} [Group W₀] {M : MatrixLGroup W₀} {T : Type V₁} [Group T]
        {ψ : ParameterImage M T} {X : ComponentForms ψ H σ places.u₀}
        (Q : CriticalPlace.{U₁,V₁,t,l,z,y} X (A.loc (.inl (.inr j'))))
        (d : Determinants L.signs ψ),
        KernelCoordinates (U.diagram p) (τ j') Q d → Q.KernelCondition d

end Langlands.Endoscopy.Tempered
