import Langlands.Stabilization.Local.WeightedPadic.UniformTraceImage
import Langlands.Stabilization.Local.WeightedPadic.PaleyWienerRealization

/-! # Separating translates of the ambient imaginary twists, MW X.3.4 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open MeasureTheory Filter
open scoped Topology Classical

namespace Langlands.Stabilization.Local.TorusSeparation
open Spectral WeightedPadic

universe v

variable {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E} {W : Type v}

/-- A finite list of translates in one inducing family, each supplied with
a nonzero height vector annihilated by projection to the ambient lattice. -/
structure Translates (O : InducedOrbit.{0,v,0} Λ W) where
  J : Type
  [fj : Fintype J]
  shift : J → RealTorus O.lattice
  y : J → O.lattice
  nonzero : ∀ j, y j ≠ 0
  vertical : ∀ j, O.q (y j) = 0

attribute [instance] Translates.fj

namespace Translates
variable {O : InducedOrbit.{0,v,0} Λ W} (A : Translates O)

def character (j : A.J) (t : RealTorus O.lattice) : ℂ := phase (A.y j) (t - A.shift j)

def polynomial (n : ℕ) (t : RealTorus O.lattice) : ℂ :=
  ∏ j, (1 - (∑ k ∈ Finset.range (n + 1), (A.character j t) ^ k) / (n + 1 : ℂ))

end Translates

def Statement : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E} {W : Type v}
    {O : InducedOrbit.{0,v,0} Λ W} (A : Translates O)
    (σ : Measure (RealTorus O.lattice)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ],
    (∀ j, σ {t | A.character j t = 1} = 0) ∧
    (∀ n, A.polynomial n ∈ phaseSpan O.lattice ∧
      (∀ j s, A.polynomial n (A.shift j + O.pull s) = 0) ∧
      (∀ t, ‖A.polynomial n t‖ ≤ (2 : ℝ) ^ Fintype.card A.J) ∧
      ∀ (r : RealTorus O.lattice → RealTorus O.lattice) (π : Equiv.Perm A.J),
        (∀ j t, A.character j (r t) = A.character (π j) t) →
          ∀ t, A.polynomial n (r t) = A.polynomial n t) ∧
    (∀ᵐ t ∂σ, Tendsto (fun n => A.polynomial n t) atTop (𝓝 1)) ∧
    ∀ g : RealTorus O.lattice → ℂ, Integrable g σ →
      Tendsto (fun n => ∫ t, A.polynomial n t * g t ∂σ) atTop (𝓝 (∫ t, g t ∂σ))

#check Translates.polynomial
#check Statement

end Langlands.Stabilization.Local.TorusSeparation
