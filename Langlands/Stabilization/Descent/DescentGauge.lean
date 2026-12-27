import Langlands.Stabilization.TwistedElliptic.TotalZero

/-! # Rational correction of the lifted cochains in MW VII.6.9 (9)–(10) -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open TwistedElliptic

universe u

namespace DescentGauge

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]

/-- Presentations of the two relative tori of the complex. `S` denotes the
simply connected torus, `T` the ambient torus and `U` the image of `1-θ`. -/
structure Presentation (D : CoeffComplex Γ) where
  S : Type u
  T : Type u
  U : Type u
  [sGroup : CommGroup S]
  [tGroup : CommGroup T]
  [uGroup : CommGroup U]
  [act : MulDistribMulAction Γ S]
  π : S →* T
  θ : T ≃* T
  n : T →* U
  ι : U →* T
  twist : ∀ t, ι (n t) = t / θ t
  proj : S →* D.B
  out : U →* D.C
  equiv : ∀ (σ : Γ) x, proj (σ • x) = D.β σ (proj x)
  square : ∀ x, out (n (π x)) = D.g (proj x)
  Z : Subgroup T
  rational : Subgroup T

attribute [instance] Presentation.sGroup Presentation.tGroup Presentation.uGroup Presentation.act

variable {D : CoeffComplex Γ} (R : Presentation D)

/-- The quotient maps, the rational image of the twisting map and the
factorization of geometric torus points by the cover and the centre. -/
def Presentation.Laws : Prop :=
  Function.Surjective R.proj ∧ (∀ a : R.S, IsLocallyConstant fun σ : Γ => σ • a) ∧
  (∀ t, R.out t = 1 ↔ ∃ y ∈ R.rational, R.n y = t) ∧ R.Z ≤ R.rational ∧
  ∀ y ∈ R.rational, ∃ b ∈ R.proj.ker, ∃ z ∈ R.Z, y = R.π b * z

/-- Result of changing the conjugator by the inverse of the lift `a`. -/
def Presentation.adjust (V : Γ → R.S) (a : R.S) (σ : Γ) : R.S := V σ / (σ • a) * a

/-- Inhomogeneous differential for the torus action. -/
def differential {S : Type u} [CommGroup S] [MulDistribMulAction Γ S]
    (b : Γ → S) (σ τ : Γ) : S := b σ * σ • b τ / b (σ * τ)

end DescentGauge

open DescentGauge

/-- The class equation is equivalent to the two lift relations. A rational
adjustment of the lift makes the residual twisting term central. -/
def DescentGaugeStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {D : CoeffComplex Γ} [Subsingleton D.A]
    (R : Presentation D), R.Laws → ∀ (x y : D.cycles) (V β : LocallyConstant Γ R.S) (t : R.U),
    (∀ σ, x.val.2.1 σ = R.proj (V σ)) → x.val.2.2 = R.out t →
    (∀ σ, y.val.2.1 σ = R.proj (β σ)) → y.val.2.2 = 1 →
    (D.classOf x = D.classOf y ↔ ∃ a : R.S,
      (∀ σ, R.adjust V a σ / β σ ∈ R.proj.ker) ∧ t / R.n (R.π a) ∈ R.out.ker) ∧
    (D.classOf x = D.classOf y →
      ∃ (a : R.S) (z : R.T) (A : LocallyConstant Γ R.S), z ∈ R.Z ∧
        t / R.n (R.π a) = (R.n z)⁻¹ ∧ R.ι (t / R.n (R.π a)) = R.θ z / z ∧
        (∀ σ, A σ = β σ / R.adjust V a σ ∧ A σ ∈ R.proj.ker) ∧
        ∀ σ τ, differential β σ τ ∈ R.proj.ker ∧
          differential A σ τ = differential β σ τ / differential V σ τ)

end Langlands.Stabilization.Descent
