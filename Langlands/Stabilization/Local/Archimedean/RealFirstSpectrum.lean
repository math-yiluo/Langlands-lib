import Langlands.Stabilization.Local.Archimedean.RealEndoscopicRho

/-! # The two spectral formulas without assembly over a K-space (MW IX.6.11) -/

noncomputable section
open Langlands.GMFamily Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Local.WeightedReal
open scoped SchwartzMap TensorProduct

namespace Langlands.Stabilization.Local.Archimedean
open CompactSystem

universe u v w r k l p t x a b c d m j

/-- Height evaluation with the first transferred coefficient, and a criterion for
IX.6.11(C) under separation of height coefficients. -/
def RealFirstHeight : Prop :=
  ∀ {C : Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    {Z : Type t} [AddCommGroup Z] [Module ℂ Z] (F : RealFirst.{u,v,w,r,k,l,p,t,x} C W Z)
    {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {D : Type d} [AddCommGroup D] [Module ℂ D]
    (U : Submodule ℂ (E → ℂ)) (hU : ∀ u : U, Function.HasTemperateGrowth u.val)
    {M : Type m} [AddCommGroup M] [Module ℂ M]
    (I : D →ₗ[ℂ] M →ₗ[ℂ] 𝓢(E, ℂ)) (R : C.Q →ₗ[ℂ] M)
    (P : FirstSpectrum.{u,v,w,r,k,l,p,t,x,a,b,c,d} F U D) (h : P.Stable),
    P.Fourier hU → P.Matches I R →
    (∀ π f X, P.Y π X (F.first f) =
      heightCoefficient (rhoPairing U hU I (R f) (P.rho h π)) X) ∧
    (Function.Injective (rhoHeights U hU I R) → ∀ ρ : D →ₗ[ℂ] U ⊗[ℂ] D,
      P.rho h = ρ.comp P.transfer ↔ ∀ π f X, P.Y π X (F.first f) =
        heightCoefficient (rhoPairing U hU I (R f) (ρ (P.transfer π))) X)

/-- IX.6.11(2) for the first compact rational map. The depth may depend on
both the input and the elliptic test. -/
def RealFirstChambers : Prop :=
  ∀ {C : Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    {Z : Type t} [AddCommGroup Z] [Module ℂ Z] (F : RealFirst.{u,v,w,r,k,l,p,t,x} C W Z)
    {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : Finset E} {A : Submodule ℝ E} (ω : parabolics Φ A → A → ℝ)
    {J : Type j} (Y : J → A → A → Z →ₗ[ℂ] ℂ),
    (∀ s π g, ∃ b : ℝ, ∀ ν, DeepContours b ν → ∀ X, chamberRead ω (Y π) ν X
      (F.S.stableTheta F.pst F.θ (F.F.groupAt s) g) = 0) →
    ∀ π f, ∃ b : ℝ, ∀ ν, DeepContours b ν → ∀ X, chamberRead ω (Y π) ν X (F.first f) = 0

def RealFirstSpectrumStatement : Prop :=
  RealFirstHeight.{u,v,w,r,k,l,p,t,x,a,b,c,d,m} ∧ RealFirstChambers.{u,v,w,r,k,l,p,t,x,a,j}

end Langlands.Stabilization.Local.Archimedean
