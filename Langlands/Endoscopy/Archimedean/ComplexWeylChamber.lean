import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.Analysis.Complex.Basic

/-! # Dominant representatives for complex spectral parameters -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean

universe u v w

namespace SpectralChamber

/-- Weak positivity in lexicographic order on real and imaginary parts. -/
def nonneg (z : ℂ) : Prop := 0 ≤ z.re ∧ (z.re = 0 → 0 ≤ z.im)

variable {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) (f : Module.Dual ℝ M)

/-- In applications the roots of the pairing are the coroots of the group. -/
def Dominant (x : M → ℂ) : Prop := ∀ i, 0 < f (P.root i) → nonneg (x (P.root i))

/-- When a pairing vanishes, keep the original choice of positive roots. -/
def Orders (x : M → ℂ) (w : P.weylGroup) : Prop :=
  Dominant P f (fun m => x (w • m)) ∧
  ∀ i, 0 < f (P.root i) → x (w • P.root i) = 0 → 0 < f (w • P.root i)

end SpectralChamber

open SpectralChamber

/-- The closed chamber determines a unique translate. Resolving vanishing
root values by the initial positive system determines the Weyl element too. -/
def ComplexWeylChamberStatement : Prop :=
  ∀ {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [Finite ι]
    [P.IsCrystallographic] (f : Module.Dual ℝ M), (∀ i, f (P.root i) ≠ 0) →
    Finite P.weylGroup ∧ ∀ x : M →ₗ[ℝ] ℂ,
      (∃! w : P.weylGroup, Orders P f x w) ∧
      ∀ w t : P.weylGroup, Dominant P f (fun m => x (w • m)) →
        Dominant P f (fun m => x (t • m)) → ∀ m, x (w • m) = x (t • m)

end Langlands.Endoscopy.Archimedean
