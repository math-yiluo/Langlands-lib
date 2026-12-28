import Langlands.Stabilization.Local.Archimedean.StableSigma
import Langlands.Stabilization.Local.Archimedean.RealEndoscopicBounds

/-! # Endoscopic coefficient of real rational theta (MW IX.6.8) -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Local.WeightedReal
open scoped SchwartzMap TensorProduct

namespace Langlands.Stabilization.Local.Archimedean
open CompactSystem

universe u v w r k l p t x a b c d m y z

variable {C : Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
  {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Type d} [AddCommGroup D] [Module ℂ D]
  {Z : Type t} [AddCommGroup Z] [Module ℂ Z]

/-- Spectral data over one relevant elliptic datum. `A₀` is the stable
subspace in the normalized tempered space of the endoscopic Levi. -/
structure FirstSpectrum (F : RealFirst.{u,v,w,r,k,l,p,t,x} C W Z)
    (U : Submodule ℂ (E → ℂ)) (D : Type d) [AddCommGroup D] [Module ℂ D] where
  A : Type b
  [add : AddCommGroup A]
  [moduleA : Module ℂ A]
  A₀ : Submodule ℂ A
  N : Type c
  [addN : AddCommGroup N]
  [moduleN : Module ℂ N]
  I : A →ₗ[ℂ] N →ₗ[ℂ] 𝓢(E, ℂ)
  R : Row F.A N
  ρ : F.ι → A →ₗ[ℂ] U ⊗[ℂ] A
  transfer : A₀ →ₗ[ℂ] D
  Y : A₀ → E → Z →ₗ[ℂ] ℂ

attribute [instance] FirstSpectrum.add FirstSpectrum.moduleA FirstSpectrum.addN FirstSpectrum.moduleN

namespace FirstSpectrum
variable {F : RealFirst.{u,v,w,r,k,l,p,t,x} C W Z} {U : Submodule ℂ (E → ℂ)}
  (P : FirstSpectrum.{u,v,w,r,k,l,p,t,x,a,b,c,d} F U D)

/-- Range condition of IX.6.4 at the summands. -/
def Stable : Prop := ∀ s π, stableSigma F.S P.A₀ P.ρ (F.F.groupAt s) π ∈
  LinearMap.range (P.A₀.subtype.lTensor (↥U))

/-- Linear section of a map onto its range. -/
def sectionOf {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (i : A →ₗ[ℂ] B) : LinearMap.range i →ₗ[ℂ] A :=
  (i.rangeRestrict.exists_rightInverse_of_surjective i.range_rangeRestrict).choose

/-- A linear lift of the coefficient to stable distributions. -/
def sigma (h : P.Stable) (s : F.F.Param) : P.A₀ →ₗ[ℂ] U ⊗[ℂ] P.A₀ :=
  let i : U ⊗[ℂ] P.A₀ →ₗ[ℂ] U ⊗[ℂ] P.A := P.A₀.subtype.lTensor (↥U)
  (sectionOf (A := U ⊗[ℂ] P.A₀) (B := U ⊗[ℂ] P.A) i).comp
    ((stableSigma F.S P.A₀ P.ρ (F.F.groupAt s)).codRestrict i.range (h s))

/-- The weighted sum of transfers, IX.6.8 (2). -/
def rho (h : P.Stable) : P.A₀ →ₗ[ℂ] U ⊗[ℂ] D :=
  ∑ s, F.F.coeff s • (P.transfer.lTensor (↥U)).comp (P.sigma h s)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The stable height identity IX.6.3 at each parameter. -/
def Fourier (hU : ∀ u : U, Function.HasTemperateGrowth u.val) : Prop :=
  ∀ s π f X, P.Y π X (F.S.stableTheta F.pst F.θ (F.F.groupAt s) f) =
    heightCoefficient (rhoPairing U hU P.I (P.R (F.F.groupAt s) f)
      (stableSigma F.S P.A₀ P.ρ (F.F.groupAt s) π)) X

/-- Compatibility of transfer and constant terms, tested on stable tempered
characters at all imaginary twists. -/
def Matches {M : Type m} [AddCommGroup M] [Module ℂ M]
    (I : D →ₗ[ℂ] M →ₗ[ℂ] 𝓢(E, ℂ)) (R : C.Q →ₗ[ℂ] M) : Prop :=
  ∀ s f g, F.S.proj (F.F.groupAt s) g = F.F.transfer s f →
    ∀ π : P.A₀, P.I π.val (P.R (F.F.groupAt s) g) = I (P.transfer π) (R f)

end FirstSpectrum

/-- The first formula (3), existence and uniqueness of the endoscopic
coefficient, and its computation using any transfer decomposition. -/
def RealEndoscopicRhoStatement : Prop :=
  RhoSpectrumStatement.{a,d,m,u} →
  ∀ {C : Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W] {J : Type y} [Fintype J]
    {Z : J → Type t} [∀ e, AddCommGroup (Z e)] [∀ e, Module ℂ (Z e)]
    (F : ∀ e, RealFirst.{u,v,w,r,k,l,p,t,x} C W (Z e))
    {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {D : Type d} [AddCommGroup D] [Module ℂ D]
    (U : Submodule ℂ (E → ℂ)) (hU : ∀ u : U, Function.HasTemperateGrowth u.val)
    {M : Type m} [AddCommGroup M] [Module ℂ M]
    (I : D →ₗ[ℂ] M →ₗ[ℂ] 𝓢(E, ℂ)) (R : C.Q →ₗ[ℂ] M)
    (P : ∀ e, FirstSpectrum.{u,v,w,r,k,l,p,t,x,a,b,c,d} (F e) U D)
    (h : ∀ e, (P e).Stable) {V : Type z} [AddCommGroup V] [Module ℂ V]
    (tr : ∀ e, V →ₗ[ℂ] Z e) (Θ : C.Q →ₗ[ℂ] V) (Y : D →ₗ[ℂ] E → V →ₗ[ℂ] ℂ),
    (∀ d, (∀ m, I d m 0 = 0) → d = 0) →
    (∀ t m, ∃ m', ∀ d, I d m' t = I d m 0) →
    (∀ S : Finset D, Dense {t : E | ∀ m, ∃ f, ∀ d ∈ S, I d (R f) t = I d m t}) →
    (∀ e, (P e).Fourier hU) → (∀ e, (P e).Matches I R) →
    (∀ e f, tr e (Θ f) = (F e).first f) →
    (∀ e π X v, Y ((P e).transfer π) X v = (P e).Y π X (tr e v)) →
    (∀ π : D, ∃ q : ∀ e, (P e).A₀, (∑ e, (P e).transfer (q e)) = π) →
    (∀ e π f X, (P e).Y π X (tr e (Θ f)) =
      heightCoefficient (rhoPairing U hU I (R f) ((P e).rho (h e) π)) X) ∧
    ∃ ρ : D →ₗ[ℂ] U ⊗[ℂ] D,
      (∀ π f X, Y π X (Θ f) = heightCoefficient (rhoPairing U hU I (R f) (ρ π)) X) ∧
      (∀ ρ' : D →ₗ[ℂ] U ⊗[ℂ] D, (∀ π f X, Y π X (Θ f) =
        heightCoefficient (rhoPairing U hU I (R f) (ρ' π)) X) → ρ' = ρ) ∧
      ∀ q : ∀ e, (P e).A₀, ρ (∑ e, (P e).transfer (q e)) = ∑ e, (P e).rho (h e) (q e)

end Langlands.Stabilization.Local.Archimedean
