import Langlands.Stabilization.Descent.DescentChiProduct
import Langlands.Stabilization.Descent.DescentTransport

/-! # Simultaneous perturbations and the limit of the ratio in VII.6.10 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Global TwistedElliptic RootCharacter Filter Topology
open scoped Classical

universe u v

/-- Data for modifying finitely many local arguments outside `V`. `Z w`
parametrizes a tuple of matching local elements. The ratio `normalized`
has the descended factor in the numerator, opposite to `second`. -/
structure TransferPerturbation {F : Type} [Field F] [NumberField F]
    {J : Type} [Fintype J] (d : J → RootCharacter F) {X : Type} (l : Filter X) where
  V : Finset (Place F)
  S : Finset (Place F)
  subset : V ⊆ S
  support : places d ⊆ S
  Z : Place F → Type
  base : ∀ w, Z w
  allowed : ∀ w, Set (Z w)
  small : ∀ w, Filter (Z w)
  ω : Place F → ℂˣ
  inner : Place F → X → ℂˣ
  second : ∀ w, Z w → ℂˣ
  normalized : ∀ w, Z w → ℂˣ
  inside : ∀ w ∈ V, Tendsto (inner w) l (𝓝 (localLimit d w))
  unramified : ∀ w ∉ S, base w ∈ allowed w ∧ second w (base w) = 1 ∧
    normalized w (base w) = 1 ∧ ω w = 1
  near : ∀ w ∈ S, w ∉ V → (small w).NeBot ∧
    (∀ᶠ a in small w, a ∈ allowed w) ∧
    (∀ᶠ a in small w, second w a = localLimit d w) ∧
    (∀ᶠ a in small w, normalized w a = ω w)

namespace TransferPerturbation

variable {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J]
  {d : J → RootCharacter F} {X : Type} {l : Filter X} (A : TransferPerturbation d l)

abbrev Choice := ∀ w, A.Z w

def Good (y : A.Choice) : Prop :=
  (∀ w ∉ A.S \ A.V, y w = A.base w) ∧ ∀ w ∉ A.V, y w ∈ A.allowed w

def II (y : A.Choice) (w : Place F) (x : X) : ℂˣ :=
  if w ∈ A.V then A.inner w x else A.second w (y w)

def outside (f : Place F → ℂˣ) : ℂˣ := ∏ᶠ w, if w ∈ A.V then 1 else f w

def comparison (y : A.Choice) (imp impBar : X → ℂˣ) (x : X) : ℂˣ :=
  (∏ᶠ w, A.II y w x) * (imp x * (impBar x)⁻¹) * A.outside (fun w => A.normalized w (y w))

end TransferPerturbation

/-- The limit calculation of the proposition of VII.6.10 with the local
comparison laws, lifted representatives and duality made explicit. -/
def DescentLimitStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J]
    {d : J → RootCharacter F} {X : Type} {l : Filter X} [l.NeBot]
    (A : TransferPerturbation d l)
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {D E : CoeffComplex Γ} [Subsingleton D.A] [Subsingleton D.C] [Subsingleton E.A]
    (q : D.Map E) (L : TransferLifts.{u,v} E),
    ∀ {P K : Type v} (p₁ : P → K) (pair : P → E.H0 →* ℂˣ) (pairBar : K → D.H0 →* ℂˣ),
      (∀ a, (pair a).comp q.onH0 = pairBar (p₁ a)) →
      ∀ (pj : P) (sBar : K), p₁ pj = sBar →
      ∀ (ratio : X → ℂˣ) (δ : ℂˣ), Tendsto ratio l (𝓝 δ) →
        (∀ z, A.Good z → ∃ (y : D.cycles) (x : E.cycles) (R : L.Representatives)
          (imp impBar : X → ℂˣ),
          (∀ σ, x.val.2.1 σ = L.π (R.V σ)) ∧ x.val.2.2 = L.ν R.c ∧
          (∀ σ, q.b (y.val.2.1 σ) = L.π (R.VBar σ)) ∧
          Tendsto imp l (𝓝 (pair pj (E.classOf x))⁻¹) ∧
          Tendsto impBar l (𝓝 (pairBar sBar (D.classOf y))⁻¹) ∧
          ratio =ᶠ[l] A.comparison z imp impBar) →
        (∃ z, A.Good z ∧ (∀ w ∉ A.V, A.normalized w (z w) = A.ω w) ∧
          Tendsto (fun a => ∏ᶠ w, A.II z w a) l (𝓝 1)) ∧
        δ = A.outside A.ω

end Langlands.Stabilization.Descent
