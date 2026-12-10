import Langlands.Representation.RealReductive.CartanShellVolume
import Langlands.Representation.RealReductive.SphericalFunction

/-! # Haar mass of Cartan shells cut out by length and `rho` -/

noncomputable section

open MeasureTheory Set

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (d : R.IwasawaCoordinates)
  {n : ℕ} (α : Fin n → Module.Dual ℝ d.split)

/-- Intersect the `rho` shell of index `l` with the Cartan length interval `[j, j + 1]`. -/
def cartanLengthShell (j l : ℕ) : Set R.zeroGroup :=
  d.cartanShell α l ∩ {g | (j : ℝ) ≤ R.cartanLength (g : G) ∧
    R.cartanLength (g : G) ≤ (j : ℝ) + 1}

/-- The length and `rho` shells are compact and cover `⁰G`. The mass bound has
exponential rate two in `rho` and a polynomial in the length. At fixed length
index the nonempty shells have `rho` indices bounded linearly in the length. -/
def CartanLengthShellVolumeStatement [MeasurableSpace R.zeroGroup]
    [BorelSpace R.zeroGroup] : Prop :=
  ∀ {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)))
    (α : Fin n → Module.Dual ℝ d.split),
    (∀ i, 0 < α i d.direction) →
    (∀ i (H : d.split),
      ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ = α i H • (b i : R.lieAlgebra)) →
    (∀ H : d.split, 2 * d.rho H = ∑ i, α i H) →
    ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
      let m := Module.finrank ℝ (d.split.toSubmodule ⊓ R.lieZeroGroup : Submodule ℝ R.lieAlgebra)
      (∀ j l, IsCompact (d.cartanLengthShell α j l)) ∧
        (⋃ j, ⋃ l, d.cartanLengthShell α j l) = univ ∧
        ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
          (∀ j l, μ (d.cartanLengthShell α j l) ≤
            ENNReal.ofReal (C * ((j : ℝ) + 1) ^ m * Real.exp (2 * (l : ℝ)))) ∧
          (∀ j l, (d.cartanLengthShell α j l).Nonempty → (l : ℝ) ≤ D * ((j : ℝ) + 1))

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
