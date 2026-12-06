import Langlands.Shimura.Unitary.Involution
import Langlands.Shimura.Unitary.Positivity

/-!
# Algebra involutions and positive involutions

This module is the general algebraic entry point for the Library's algebra involutions
and their positivity. It adds no declaration: importing it makes the following
available under their existing names.

* `Langlands.Shimura.AlgebraInvolution R A` (module `Langlands.Shimura.Unitary.Involution`):
  an `R`-linear map `A → A` that fixes `1`, reverses products and is involutive. Its API
  includes the induced bijection `AlgebraInvolution.units` of `Aˣ`
  (`a ↦ σ a`, reversing products), the automorphism `AlgebraInvolution.inverseUnits`
  (`a ↦ σ (a⁻¹)`), the construction `AlgebraInvolution.ofStar` from a star ring
  structure, and scalar extension `AlgebraInvolution.baseChange`.
* `Langlands.Shimura.AlgebraInvolution.IsPositive σ` (module
  `Langlands.Shimura.Unitary.Positivity`), for a real algebra `A`: for every `x ≠ 0`, the
  trace of left multiplication by `σ x * x` on `A` is positive.

The declarations stay in the namespace `Langlands.Shimura`, where they were introduced
for unitary Shimura data; the notions themselves concern arbitrary algebras, and the
Library's real reductive groups (`Langlands.Representation.RealReductive.Basic`) use them
through this module.
-/
