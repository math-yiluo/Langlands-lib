import Langlands.Stabilization.TwistedElliptic.TotalZero
import Mathlib.Analysis.Complex.Basic

/-! # Lifts of the transfer cocycles in MW VII.6.10 (5) -/

set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open TwistedElliptic

universe u v

/-- Ambient groups for the two computations with lifts. `G` carries the
simply connected calculation and `H` includes the twisted component.
`B`, `T`, `C` are torus points before passage to the quotients. -/
structure TransferLifts {Γ : Type u} [Group Γ] (E : CoeffComplex Γ) where
  G : Type v
  H : Type v
  B : Type v
  T : Type v
  C : Type v
  [groupG : Group G]
  [groupH : Group H]
  [commB : CommGroup B]
  [commT : CommGroup T]
  [commC : CommGroup C]
  ρ : G →* H
  act : Γ →* Monoid.End G
  twist : Γ →* Monoid.End B
  i : B →* G
  j : T →* H
  k : C →* H
  k_inj : Function.Injective k
  liftMap : B →* T
  square : ∀ b, ρ (i b) = j (liftMap b)
  η : H
  diff : T →* C
  diff_eq : ∀ a, k (diff a) = (j a * η / j a) / η
  π : B →* E.B
  ν : C →* E.C
  equivariant : ∀ σ b, π (twist σ b) = E.β σ (π b)
  chain : ∀ b, ν (diff (liftMap b)) = E.g (π b)
  rationalG : Subgroup G
  rationalT : Subgroup T
  killB : ∀ b, i b ∈ rationalG → π b = 1
  killC : ∀ a ∈ rationalT, ν (diff a) = 1

attribute [instance] TransferLifts.groupG TransferLifts.groupH TransferLifts.commB
  TransferLifts.commT TransferLifts.commC

namespace TransferLifts

variable {Γ : Type u} [Group Γ] {E : CoeffComplex Γ} (L : TransferLifts.{u,v} E)

/-- The two prefactors `a`, `aBar` precede the Galois differences of `g`, `u`.
The descended cocycle is transported to the ambient torus by `r`. -/
structure Representatives where
  g : L.G
  t₁ : L.B
  r : L.G
  u₀ : L.G
  a : Γ → L.G
  aBar : Γ → L.G
  V : Γ → L.B
  VBar : Γ → L.B
  z : L.T
  r₀ : L.H
  ηd : L.H
  c : L.C
  factor : g = L.i t₁ * r * u₀
  transport : ∀ σ b, L.i (L.twist σ b) = a σ * L.act σ (L.i b) / a σ
  original : ∀ σ, L.i (V σ) = a σ * L.act σ g / g
  descended : ∀ σ, L.i (VBar σ) = r * (aBar σ * L.act σ u₀ / u₀) / r
  discrepancy : ∀ σ, (a σ * L.act σ r / r) / (r * aBar σ / r) ∈ L.rationalG
  rational : z ∈ L.rationalT
  lift_r : L.ρ r = (L.j z)⁻¹ * r₀
  conjugate : r₀ * ηd / r₀ = L.η
  centralizes : L.ρ u₀ * ηd / L.ρ u₀ = ηd
  component : L.k c = (L.ρ g * ηd / L.ρ g) / L.η

end TransferLifts

/-- Recover the two boundary equations from factorization and rationality,
then compare both the cohomology classes and their dual evaluations. -/
def DescentTransportStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {D E : CoeffComplex Γ} [Subsingleton D.A] [Subsingleton D.C] [Subsingleton E.A]
    (q : D.Map E) (y : D.cycles) (x : E.cycles)
    (L : TransferLifts.{u,v} E) (R : L.Representatives),
    (∀ σ, x.val.2.1 σ = L.π (R.V σ)) → x.val.2.2 = L.ν R.c →
    (∀ σ, q.b (y.val.2.1 σ) = L.π (R.VBar σ)) →
    (∀ σ, x.val.2.1 σ = E.β σ (L.π R.t₁) / L.π R.t₁ * q.b (y.val.2.1 σ)) ∧
    x.val.2.2 = E.g (L.π R.t₁) ∧ E.classOf x = q.onH0 (D.classOf y) ∧
    ∀ {P K : Type v} (p₁ : P → K) (pair : P → E.H0 →* ℂˣ) (pairBar : K → D.H0 →* ℂˣ),
      (∀ a, (pair a).comp q.onH0 = pairBar (p₁ a)) →
      ∀ (pj : P) (sBar : K), p₁ pj = sBar → pair pj (E.classOf x) = pairBar sBar (D.classOf y)

end Langlands.Stabilization.Descent
