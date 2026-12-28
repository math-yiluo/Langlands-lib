import Langlands.Stabilization.Local.Archimedean.RealStableBounds
import Langlands.Stabilization.Local.EndoscopicTheta

/-! # Uniform bounds and chamber cancellation after real transfer (MW IX.6.6) -/

noncomputable section
open Classical Langlands.GMFamily Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Local.Archimedean
open CompactSystem

universe u v w r k l p t x j y m n z h

/-- First map at a relevant elliptic datum after descent of the stable rows.
The identity parameter, when present, is included in `F`. -/
structure RealFirst (C : Tests.{u,v}) (W : Type k) [Group W] [TopologicalSpace W]
    (Z : Type t) [AddCommGroup Z] [Module ℂ Z] where
  ι : Type w
  A : ι → Tests.{u,v}
  B : ι → Tests.{u,v}
  S : StableSystem.{u,v,w,r,k} A B W
  F : EndoscopicFamily.{u,v,w,k,l} C B W
  U : Type p
  [add : AddCommGroup U]
  [moduleU : Module ℂ U]
  pst : U →ₗ[ℂ] Z
  θ : Row A U
  κ : ι → Type x
  types : ∀ G, Finset (κ G) → Submodule ℂ (A G).Q

attribute [instance] RealFirst.add RealFirst.moduleU

namespace RealFirst
variable {C : Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    {Z : Type t} [AddCommGroup Z] [Module ℂ Z] (D : RealFirst.{u,v,w,r,k,l,p,t,x} C W Z)

abbrev base : Row D.A Z := fun H => D.pst.comp (D.θ H)

def first : C.Q →ₗ[ℂ] Z := D.F.theta D.S D.base

/-- Descent and bounded representatives of transferred test classes. -/
def BoundedTransfer {τ : Type j} (T : Finset τ → Submodule ℂ C.Q) : Prop :=
  ∀ s, D.S.Descends D.base (D.F.groupAt s) ∧
    ∀ Ω, ∃ Ω', ∀ f ∈ T Ω, D.F.transfer s f ∈
      (D.types (D.F.groupAt s) Ω').map (D.S.proj (D.F.groupAt s))

end RealFirst

/-- Uniform bounds on the elliptic transfers of an assembled row and the
chamber identity IX.6.6 (1) under elliptic spectral transfer. -/
def RealEndoscopicBoundsStatement : Prop :=
  EndoscopicFamily.FamilyStatement.{u,v,w,r,t,k,l} →
  ∀ {C : Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W] {J : Type y} [Fintype J]
    {Z : J → Type t} [∀ e, AddCommGroup (Z e)] [∀ e, Module ℂ (Z e)]
    (D : ∀ e, RealFirst.{u,v,w,r,k,l,p,t,x} C W (Z e))
    {τ : Type j} (T : Finset τ → Submodule ℂ C.Q)
    {V : Type m} [AddCommGroup V] [Module ℂ V] (tr : ∀ e, V →ₗ[ℂ] Z e) (Θ : C.Q →ₗ[ℂ] V),
    (∀ e, (D e).BoundedTransfer T) → (∀ e f, tr e (Θ f) = (D e).first f) →
    (∀ {β : Type n} [Nonempty β] [SemilatticeSup β] (L : ∀ e, β → Submodule ℂ (Z e)),
      (∀ e, Monotone (L e)) →
      (∀ e s, RowBound (D e).types (L e) ((D e).S.stableTheta (D e).pst (D e).θ)
        ((D e).F.groupAt s)) →
      ∀ Ω, ∃ b, ∀ f ∈ T Ω, ∀ e, tr e (Θ f) ∈ L e b) ∧
    ∀ {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {R : Finset E} {a : Submodule ℝ E} (ω : parabolics R a → a → ℝ)
      {Rep : Type h} (Y : Rep → a → a → V →ₗ[ℂ] ℂ)
      (Y' : ∀ e, Rep → a → a → Z e →ₗ[ℂ] ℂ),
      (∀ π ν X x, Y π ν X x = ∑ e, Y' e π ν X (tr e x)) →
      (∀ e s, ∀ Ω, ∃ b, ∀ f ∈ (D e).types ((D e).F.groupAt s) Ω,
        ∀ π ν, DeepContours b ν → ∀ X, chamberRead ω (Y' e π) ν X
          ((D e).S.stableTheta (D e).pst (D e).θ ((D e).F.groupAt s) f) = 0) →
      ∀ Ω, ∃ b, ∀ f ∈ T Ω, ∀ π ν, DeepContours b ν → ∀ X, chamberRead ω (Y π) ν X (Θ f) = 0

end Langlands.Stabilization.Local.Archimedean
