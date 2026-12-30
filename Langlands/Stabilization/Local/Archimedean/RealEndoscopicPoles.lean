import Langlands.Stabilization.Local.Archimedean.RealEndoscopicBounds
import Langlands.Stabilization.Local.Archimedean.StableFourierComparison

/-! # Uniform finite polar bounds for compact rational theta (MW IX.6.6) -/

noncomputable section
open Classical Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Local.WeightedReal
open scoped SchwartzMap

namespace Langlands.Stabilization.Local.Archimedean
open CompactSystem

universe u v w r k l p t x j y m a b h

/-- A Schwartz spectrum on the imaginary axis with an extension analytic
away from the specified finite family of affine hyperplanes. -/
def HasPolarBound {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : Type b} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (axis : E → V) (Y : E → ℂ) (H : GammaMonomial V) : Prop :=
  ∃ F, HeightSpectrum axis Y F ∧ ∀ z, (∀ h ∈ H, h.1 z + h.2 ≠ 0) → AnalyticAt ℂ F z

/-- Pass finite hyperplanes uniform on fixed types from stable rows to the
assembled row, for one fixed elliptic distribution at a time. -/
def RealEndoscopicPolesStatement : Prop :=
  RealEndoscopicBoundsStatement.{u,v,w,r,k,l,p,t,x,j,y,m,b,a,h} →
  EndoscopicFamily.FamilyStatement.{u,v,w,r,t,k,l} →
  ∀ {C : Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W] {J : Type y} [Fintype J]
    {Z : J → Type t} [∀ e, AddCommGroup (Z e)] [∀ e, Module ℂ (Z e)]
    (D : ∀ e, RealFirst.{u,v,w,r,k,l,p,t,x} C W (Z e))
    {τ : Type j} (T : Finset τ → Submodule ℂ C.Q)
    {M : Type m} [AddCommGroup M] [Module ℂ M] (tr : ∀ e, M →ₗ[ℂ] Z e) (Θ : C.Q →ₗ[ℂ] M),
    (∀ e, (D e).BoundedTransfer T) → (∀ e f, tr e (Θ f) = (D e).first f) →
  ∀ {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {V : Type b} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (axis : E → V) (bad : Set ((V →L[ℂ] ℂ) × ℂ))
    (Y : E → M →ₗ[ℂ] ℂ) (Y' : ∀ e, E → Z e →ₗ[ℂ] ℂ),
    (∀ X v, Y X v = ∑ e, Y' e X (tr e v)) →
    (∀ e s Ω, ∃ H : Finset bad, ∀ f ∈ (D e).types ((D e).F.groupAt s) Ω,
      HasPolarBound axis (fun X => Y' e X ((D e).S.stableTheta (D e).pst (D e).θ
        ((D e).F.groupAt s) f)) (H.image Subtype.val)) →
    ∀ Ω, ∃ H : GammaMonomial V, ↑H ⊆ bad ∧ ∀ f ∈ T Ω,
      HasPolarBound axis (fun X => Y X (Θ f)) H

end Langlands.Stabilization.Local.Archimedean
