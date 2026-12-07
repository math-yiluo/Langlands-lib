import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Langlands.HarmonicAnalysis.Basic

/-! # Transfer of test functions along the power shift on products of algebras -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

universe u

/-- The power shift `Y ↦ ((1 + Y i) ^ r i - 1)ᵢ` on a product of rings. -/
def powerShift {ι : Type*} {C : ι → Type*} [∀ i, Ring (C i)] (r : ι → ℕ) (Y : ∀ i, C i) :
    ∀ i, C i :=
  fun i => (1 + Y i) ^ r i - 1

/-- On a finite product of finite-dimensional algebras over nonarchimedean local fields of
characteristic zero, with positive exponents `r i`, every Schwartz–Bruhat function `g` has a
Schwartz–Bruhat function `f` and a neighborhood `N` of zero such that, for every `Y ∈ N`, the
value of `f` at each conjugate of `Y` is the value of `g` at the same conjugate of the power
shift of `Y`, and `Y` and its power shift have the same commuting units. -/
def PowerShiftTestTransferStatement : Prop :=
  ∀ (ι : Type u) [Fintype ι] (K : ι → Type u) [∀ i, Field (K i)] [∀ i, ValuativeRel (K i)]
    [∀ i, TopologicalSpace (K i)] [∀ i, IsNonarchimedeanLocalField (K i)] [∀ i, CharZero (K i)]
    (C : ι → Type u) [∀ i, Ring (C i)] [∀ i, Algebra (K i) (C i)]
    [∀ i, FiniteDimensional (K i) (C i)] [∀ i, TopologicalSpace (C i)]
    [∀ i, IsModuleTopology (K i) (C i)] (r : ι → ℕ), (∀ i, 0 < r i) →
    ∀ g : SchwartzBruhat (∀ i, C i),
      ∃ N ∈ nhds (0 : ∀ i, C i), ∃ f : SchwartzBruhat (∀ i, C i), ∀ Y ∈ N,
        (∀ γ : (∀ i, C i)ˣ, f (↑γ⁻¹ * Y * ↑γ) = g (↑γ⁻¹ * powerShift r Y * ↑γ)) ∧
        (∀ γ : (∀ i, C i)ˣ, Commute (γ : ∀ i, C i) Y ↔ Commute (γ : ∀ i, C i) (powerShift r Y))

end Langlands.HarmonicAnalysis.UnitConjugation
