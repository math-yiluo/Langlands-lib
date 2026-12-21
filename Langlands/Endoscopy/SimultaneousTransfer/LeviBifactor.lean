import Langlands.Endoscopy.SimultaneousTransfer.Bifactor

namespace Langlands.Endoscopy.SimultaneousTransfer.Bifactor

open Principal

universe u v w

variable {F : Type u} [Field F]

/-- The two terms have the same root data after identifying their fields. -/
def Transport (r s : RootTerm F) : Prop :=
  ∃ e : r.K ≃ₐ[F] s.K, r.typeTwo = s.typeTwo ∧ r.dualNorm = s.dualNorm ∧
    e (r.norm : r.K) = (s.norm : s.K) ∧ e (r.a : r.K) = (s.a : s.K) ∧
    ∀ (z : r.Kˣ) (z' : s.Kˣ), e (z : r.K) = (z' : s.K) → r.χ z = s.χ z'

/-- Embed the retained orbits. Among the extra orbits, fixed points have
trivial contributions and two-cycles have reciprocal contributions. -/
def RootRestriction (r s : RootProduct F) : Prop :=
  ∃ i : r.Orbit ↪ s.Orbit, (∀ a, Transport (r.term a) (s.term (i a))) ∧
    ∃ τ : {j // j ∉ Set.range i} → {j // j ∉ Set.range i}, Function.Involutive τ ∧
      (∀ j, τ j = j → (s.term j.val).χ = 1 ∨ (s.term j.val).dualNorm = 1) ∧
      (∀ j, τ j ≠ j → (s.term j.val).value * (s.term (τ j).val).value = 1)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Adjoint maps carrying the geometric class forward and the dual class back. -/
def PairingRestriction (p q : PairingTerm F) : Prop :=
  ∃ (f : p.X.Map q.X) (g : q.Y.Map p.Y),
    TorusComplex.Natural f g p.pairing q.pairing ∧
    (∃ u, q.geometric = f.push p.geometric * q.X.boundary u) ∧
    (∃ v, p.dual = g.push q.dual * p.Y.boundary v)

/-- A criterion for comparison of relative factors, and of factors normalized
at one related pair. The relation can be restricted to any common locus. -/
def LeviBifactorStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : Type v} {E : Type w}
    (b : Bifactor F D) (B : Bifactor F E) (R : D → E → Prop),
    (∀ x y, R x y → RootRestriction (b.roots x) (B.roots y)) →
    (∀ x y, R x y → ∀ x' y', R x' y' → PairingRestriction (b.cycles x x') (B.cycles y y')) →
    (∀ x y, R x y → ∀ x' y', R x' y' → b.relative x x' = B.relative y y') ∧
    ∀ (δ : D → ℂˣ) (Δ : E → ℂˣ) (c : ℂˣ), b.IsFactor δ → B.IsFactor Δ →
      (∃ x y, R x y ∧ δ x = c * Δ y) → ∀ x y, R x y → δ x = c * Δ y

end Langlands.Endoscopy.SimultaneousTransfer.Bifactor
