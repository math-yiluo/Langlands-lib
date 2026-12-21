import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Order.Interval.Finset.Basic

/-! # Comparing unipotent expansions before central projection -/

universe u v w t

namespace Langlands.Stabilization.Geometric

open Finset

/-- Compare two noninvariant unipotent expansions on each Levi. The enlarged
integrals `J'` are already evaluated on tests extended by the unramified unit.
`r` is the unit integral at the added places and `ind` gives the matrix of
induction of the remaining orbit. Only the diagonal integrals at the original
places must be linearly independent. -/
def UnipotentReturnStatement : Prop :=
  ∀ {Λ : Type u} [PartialOrder Λ] [LocallyFiniteOrderBot Λ] [LocallyFiniteOrder Λ]
    {U : Λ → Type v} [∀ M, Fintype (U M)]
    {U' : Λ → Type w} [∀ M, Fintype (U' M)] {Test : Λ → Type t}
    (W : Λ → ℂ) (_hW : ∀ G, W G ≠ 0)
    (a : ∀ M, U M → ℂ) (b : ∀ M, U' M → ℂ)
    (J : ∀ G M, U M → Test G → ℂ) (J' : ∀ G M, U' M → Test G → ℂ)
    (r : ∀ M (_L : Λ), U' M → ℂ) (ind : ∀ M L, U' M → U L → ℂ),
    (∀ G (f : Test G),
      (∑ M ∈ Iic G, W M / W G * ∑ x, a M x * J G M x f) =
       ∑ M ∈ Iic G, W M / W G * ∑ y, b M y * J' G M y f) →
    (∀ G M, M ≤ G → ∀ y (f : Test G),
      J' G M y f = ∑ L ∈ Icc M G, r M L y * ∑ x, ind M L y x * J G L x f) →
    (∀ G, LinearIndependent ℂ (J G G)) →
    ∀ G (x : U G),
      a G x = ∑ M ∈ Iic G, W M / W G * ∑ y, b M y * r M G y * ind M G y x

end Langlands.Stabilization.Geometric
