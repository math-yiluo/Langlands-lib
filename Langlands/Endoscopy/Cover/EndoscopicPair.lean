import Langlands.Endoscopy.Cover.PinningCorrection
import Langlands.Endoscopy.Cover.PseudoFundamental
import Mathlib.RepresentationTheory.Intertwining

/-! # The endoscopic pair in simple coroot coordinates

Kaletha, *Covers of reductive groups and functoriality*, (3.1.3).
-/

noncomputable section

namespace Langlands.Endoscopy.Cover

open Multiplicative Parameter

universe u v w t r

section

variable {I N Y W : Type*} [AddCommGroup N] [AddCommGroup Y] [Group W]

/-- The point of the adjoint dual torus specified by its simple root values. -/
def adjointPoint (e : Module.Basis I ℤ N) (d : I → ℂˣ) : DualPoints N :=
  (e.constr ℤ (fun i => Additive.ofMul (d i))).toAddMonoidHom.toMultiplicativeLeft

/-- Induced map from the dual torus to its adjoint quotient. -/
def adjointMap {τ : Representation ℤ W N} {ρ : Representation ℤ W Y}
    (f : τ.IntertwiningMap ρ) : DualPoints Y →* DualPoints N where
  toFun a := a.comp f.toLinearMap.toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The factor in (2.6.2) after correcting the Tits section by `x⁻¹`. -/
def correctedFactor [TopologicalSpace W] (ρ : Representation ℤ W Y)
    (z : TwoCocycle ρ) (x : W → DualPoints Y) (σ δ : W) : DualPoints Y :=
  TwoCocycle.eval ρ z (σ, δ) * x (σ * δ) * (x σ * dualAct ρ σ (x δ))⁻¹

end

/-- Convert signed simple root coordinates satisfying the factor set equation
into the cochain on the coroot lattice in (3.1.3). The last two clauses describe
the lifts for (2.6.2) and the change by an adjoint coboundary. -/
def EndoscopicPairStatement : Prop :=
  ∀ (W : Type u) [Group W] [TopologicalSpace W] (n : ℕ)
    (I : Type v) (X : Type w) (Y : Type t) (N : Type r)
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup N]
    (P : RootPairing I ℤ X Y) (b : P.Base) (e : Module.Basis b.support ℤ N)
    (ρ : Representation ℤ W Y) (τ : Representation ℤ W N) (f : τ.IntertwiningMap ρ)
    (π : W →* Equiv.Perm b.support) (m : W → ComplexGL n)
    (U : b.support → ℂ → ComplexGL n) (ε : W → b.support → ℂˣ) (z : TwoCocycle ρ),
    let c := fun σ => adjointPoint e (ε σ)
    (∀ i : b.support, f (e i) = P.coroot i) →
    (∀ σ i, τ σ (e i) = e (π σ i)) →
    IsLocallyConstant π → IsLocallyConstant m → m 1 = 1 →
    (∀ i, Function.Injective (U i)) → RootMultiplier U π m ε →
    (∀ σ i, ε σ i ^ 2 = 1) →
    (∀ σ δ i, simpleValues P b (TwoCocycle.eval ρ z (σ, δ)) i =
      ε σ i * ε δ ((π σ)⁻¹ i) * (ε (σ * δ) i)⁻¹) →
    IsLocallyConstant c ∧ c 1 = 1 ∧ c ^ 2 = 1 ∧
    (∀ σ δ, c σ * dualAct τ σ (c δ) = c (σ * δ) *
      TwoCocycle.eval τ (cocyclePull τ ρ f.toLinearMap f.isIntertwining z) (σ, δ)) ∧
    (∃ x : W → DualPoints Y, IsLocallyConstant x ∧ x 1 = 1 ∧ ∀ σ, adjointMap f (x σ) = c σ) ∧
    (∀ x : W → DualPoints Y, (∀ σ, adjointMap f (x σ) = c σ) →
      ∀ σ δ, correctedFactor ρ z x σ δ ∈ (adjointMap f).ker) ∧
    ∀ d : b.support → ℂˣ, (∀ i, d i ^ 2 = 1) →
      adjointPoint e d ^ 2 = 1 ∧ ∀ σ,
        adjointPoint e (fun i => d i * (d ((π σ)⁻¹ i))⁻¹ * ε σ i) =
          adjointPoint e d * (dualAct τ σ (adjointPoint e d))⁻¹ * c σ

end Langlands.Endoscopy.Cover
