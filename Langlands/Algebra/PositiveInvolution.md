# Algebra involutions and positive involutions

Module `Langlands.Algebra.PositiveInvolution`. It contains no declaration of its own: it
imports `Langlands.Shimura.Unitary.Involution` and `Langlands.Shimura.Unitary.Positivity`
and so makes the following notions available, under their existing names in the
namespace `Langlands.Shimura`, to modules outside the unitary Shimura development.

- `AlgebraInvolution R A`: for a commutative ring `R` and an `R`-algebra `A`, an `R`-linear
  map `A → A` with `σ 1 = 1`, `σ (a * b) = σ b * σ a` and `σ (σ a) = a`. With it come the
  action `AlgebraInvolution.units` on `Aˣ` (`a ↦ σ a`, reversing products), the
  multiplicative equivalence `AlgebraInvolution.inverseUnits` (`a ↦ σ (a⁻¹)`), the
  construction `AlgebraInvolution.ofStar` from a star ring with trivial star on `R`, and
  the scalar extension `AlgebraInvolution.baseChange`.
- `AlgebraInvolution.IsPositive σ`, for a real algebra `A`: for every `x ≠ 0`, the trace of
  left multiplication by `σ x * x` on `A` is positive, `0 < Tr_{A/ℝ}(L_{σ(x) x})`. The
  Positivity module also proves positivity of conjugate transpose on complex matrices
  (`trace_mulLeft_conjTranspose_mul_self_pos`) and of the placewise conjugate transpose
  `piConjTranspose` (`piConjTranspose_isPositive`).

These notions were introduced for the involutions of unitary Shimura data, but they
concern arbitrary algebras. The structure of a linear real reductive group
(`Langlands.RealReductive.RealReductiveGroup`, module
`Langlands.Representation.RealReductive.Basic`) imports its involution and positivity
condition through this module. Both imported modules are unchanged, and no definition is
duplicated.
