import Langlands.Stabilization.Local.EndoscopicAssembly
import Langlands.Stabilization.Local.EndoscopicSpectrum
import Langlands.Stabilization.Local.LatticeDescent

/-! # Elliptic transfer and the two height lattices in MW VIII.3.6 -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.EndoscopicSpectrum
open Spectral Schwartz Endoscopy.SimultaneousTransfer LatticeDescent

universe u v w t r s

/-- Restriction of coefficients in a common affine chart. Values outside each
lattice are taken to be zero. -/
def RestrictionStatement : Prop :=
  ∀ {V : Type v} [AddCommGroup V] [Module ℝ V] {Λ Γ : AddSubgroup V},
    FullLattice Λ → Multiples Γ Λ → ∀ {κ : Type v} (coroot : κ → V) (c : V → ℂ),
    (∀ x ∉ Λ, c x = 0) → (∀ x ∉ Γ, c x = 0) →
    Good coroot (fun x : Γ => c x) →
    Good coroot (fun x : Λ => c x) ∧
    ∀ μ : V →ₗ[ℝ] ℝ, series (fun x : Λ => c x) (QuotientAddGroup.mk μ) =
      series (fun x : Γ => c x) (QuotientAddGroup.mk μ)

/-- The character decomposition and the transfer equation yield the elliptic
case of the spectral identity for the assembled map. -/
def EllipticStatement : Prop :=
  ∀ {M : LeviChart.{u,v,w}} [Module ℝ M.A] {D : Diagram.{u,w,t}} [Fintype D.E]
    (P : TransferChart.{u,v,w,t,r} M D) {X : Type s} [AddCommGroup X] [Module ℂ X]
    (Φ : X →ₗ[ℂ] (M.A → D.Extended)) (θ : X →ₗ[ℂ] M.orb.almost.Q),
    P.Realizes Φ θ → ∀ (Λ : AddSubgroup M.A) (Γ : D.E → AddSubgroup M.A),
    FullLattice Λ → (∀ e, Multiples (Γ e) Λ) → (∀ i, M.orb.ht i ∈ Λ) →
    ∀ {κ : Type v} (coroot : κ → M.A) (T : M.orb.compact.Q →ₗ[ℂ] ℂ)
      (π : ∀ e, (D.stable (D.top e)).Q →ₗ[ℂ] ℂ),
    (∀ q, T q = ∑ e, π e (P.T (P.coord q) e)) → ∀ x : X,
    (∀ e y, y ∉ Γ e → Φ x y (D.top e) = 0) →
    (∀ e, Good coroot (fun y : Γ e => π e (Φ x y (D.top e)))) →
    (∀ e y, y ∉ Λ → Φ x y (D.top e) = 0) ∧
    Good coroot (fun y : Λ => T (M.orb.component y (θ x))) ∧
    ∀ μ : M.A →ₗ[ℝ] ℝ,
      series (fun y : Λ => T (M.orb.component y (θ x))) (QuotientAddGroup.mk μ) =
        ∑ e, series (fun y : Γ e => π e (Φ x y (D.top e))) (QuotientAddGroup.mk μ)

def EndoscopicPeriodsStatement : Prop := RestrictionStatement.{v} ∧
  (FourierSeriesStatement.{v} → EllipticStatement.{u,v,w,t,r,s})

end Langlands.Stabilization.Local.EndoscopicSpectrum
