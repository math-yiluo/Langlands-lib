import Langlands.Stabilization.Local.Archimedean.RealEndoscopicBounds
import Langlands.Stabilization.Local.Archimedean.RealAssembly
import Langlands.Endoscopy.Archimedean.CompactTransfer

/-! # Compact types on the components of real endoscopic theta (MW IX.6.6) -/

noncomputable section
open Classical Langlands.Analysis Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Archimedean
open scoped Manifold

namespace Langlands.Stabilization.Local.Archimedean
open CompactSystem

universe w r k l p t x j y i

/-- A family of almost compact classes on the components, localized in
one common height coordinate. -/
def localizeComponents {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {I : Type i} (P : I → HeightComponent H) (v : ∀ i, (P i).fin)
    (b : ManifoldTestFunction 𝓘(ℝ, H) H) : ∀ i, (P i).I :=
  fun i => (P i).cut (v i).val b

/-- Uniform two-sided compact types for representatives of all cutoffs of
the assembled theta map, using simultaneous compact transfer control. -/
def RealEndoscopicTypesStatement : Prop :=
  RealEndoscopicBoundsStatement.{0,0,w,r,k,l,p,t,x,j,y,i,y,0,0} →
  EndoscopicFamily.FamilyStatement.{0,0,w,r,t,k,l} →
  ∀ {C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W] {J : Type y} [Fintype J]
    {Z : J → Type t} [∀ e, AddCommGroup (Z e)] [∀ e, Module ℂ (Z e)]
    (D : ∀ e, RealFirst.{0,0,w,r,k,l,p,t,x} C W (Z e))
    {τ : Type j} (types : Finset τ → Submodule ℂ C.Q)
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {I : Type i} [Finite I] (P : I → HeightComponent H)
    (tr : ∀ e, (∀ i, (P i).fin) →ₗ[ℂ] Z e) (Θ : C.Q →ₗ[ℂ] (∀ i, (P i).fin)),
    (∀ e, (D e).BoundedTransfer types) → (∀ e f, tr e (Θ f) = (D e).first f) →
  ∀ (A : I → CompactTransfer.Tests.{0,0}) (B : J → CompactTransfer.Target.{0,0})
    (T : ∀ e, CompactTransfer.Source A →ₗ[ℂ] (B e).Stable)
    (q : CompactTransfer.Source A →ₗ[ℂ] (∀ i, (P i).I))
    (cut : ∀ e, ManifoldTestFunction 𝓘(ℝ, H) H → Z e →ₗ[ℂ] (B e).Stable),
    CompactTransfer.Control A B T → (∀ f g, (∀ e, T e f = T e g) → q f = q g) →
    (∀ v b, ∃ g, q g = localizeComponents P v b ∧ ∀ e, T e g = cut e b (tr e v)) →
  ∀ (L : ∀ e, (∀ d, Finset (B d).Types) → Submodule ℂ (Z e)),
    (∀ e, Monotone (L e)) → (∀ e Ω, ∀ v ∈ L e Ω, ∀ b, (B e).Image (Ω e) (cut e b v)) →
    (∀ e s, RowBound (D e).types (L e) ((D e).S.stableTheta (D e).pst (D e).θ)
      ((D e).F.groupAt s)) →
    ∀ Ω, ∃ ΩM : Finset (CompactTransfer.Types A), ∀ f ∈ types Ω, ∀ b,
      ∃ g, CompactTransfer.HasTypes A ΩM g ∧ q g = localizeComponents P (Θ f) b

end Langlands.Stabilization.Local.Archimedean
