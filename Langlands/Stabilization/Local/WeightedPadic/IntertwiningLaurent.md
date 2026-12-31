# Laurent polynomials on the torus of twists

The module develops the Laurent polynomial arguments for the compact pictures
in `StandardIntertwining`. The pointwise topology `ComplexTwist.topology` from
[TwistIdentity](TwistIdentity.md) is the induced topology in
`IntertwinerFraction.Continues`. The character `ComplexTwist.unitary`
evaluates the phases of `SpectralMeasure`.

## Local uniqueness

Distinct heights give characters differing arbitrarily close to the identity.
Indeed choose a real linear form taking their difference to one, multiply by
π divided by a sufficiently large integer \(n\), and pass to the torus.
The quotient of the resulting phases has \(n\)-th power \(-1\).

`phase_coeff` proves linear independence on an identity neighbourhood with
coefficients in any complex vector space. To remove the term at \(a\) from a
relation, translate by a small \(u\) and subtract the original relation times
its phase at \(a\). The new relation still holds near zero. To show that the
coefficient at \(x\ne a\) vanishes, take \(u\) separating \(x\) from \(a\)
and apply induction to the shorter sum. The remaining single term then
vanishes as well.

`coeff` and `coeff_imaginary` translate this result to a neighbourhood of any
complex or imaginary twist. The nonvanishing locus of a nonzero polynomial is
therefore dense in either parameter space. `FiniteExpansion` expresses finite
Laurent support of a function and has closure lemmas for sums, scalar products
and linear maps. In particular two finite expansions agreeing on a nonempty
open set agree everywhere.

## Projection of degrees

For a projection of lattices \(ρ\), `slice ρ a` keeps just the terms of
projected degree \(ρ(a)\) and subtracts \(a\) from the retained exponents.
The result has support in the kernel and has nonzero constant coefficient
if the original coefficient at \(a\) was nonzero. `slice_identity` applies
this operation to both sides of a numerator identity with a fixed vector
and scalar denominator. It assumes the identity holds on the imaginary
translates from an ambient neighbourhood. Grouping by projected degree
turns it into a relation in ambient phases. Local uniqueness identifies the
terms of degree \(ρ(a)\) and the common monomial cancels.

These are elementary deductions from the phase and Laurent formulas in
`SpectralMeasure` and `StandardIntertwining`. They do not assume convergence
of any particular intertwining integral.
