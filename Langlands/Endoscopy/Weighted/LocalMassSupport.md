# Integral representatives and support of the unweighted class sum

`LieSumData.HasIntegralCoset` means that $g^{-1}\cdot x_c$ belongs to
the unit lattice for at least one rational class $c$ and some group
element $g$. For a local Lie family at a regular parameter, with
`C.Integral` and `InvariantFrame ρ e`, `LocalLieFamily.mass_ne_zero_iff`
identifies this condition with nonvanishing of the unweighted mass
with all class coefficients equal to one. Under the same hypotheses,
`mass_pos_of_mem` gives strict positivity of its real part whenever the
condition holds.

This generalizes the nonvanishing argument at the end of the proof of
Halleck-Dubé, Lemma 16.20, p. 159, after (16.4.2). An integral conjugate
in any rational class suffices. Existence of such a conjugate and the
transfer identity (16.4.2) are separate questions.

For arbitrary Lie sum data, failure of the condition makes the unit
indicator vanish on every quotient, so the unweighted mass vanishes for
any choice of coefficients. In the positive direction, assume the
ambient group is second countable, the discriminant factors are positive
and an open subgroup $K$ preserves the lattice. With trivial coefficients
the densities have nonnegative real part. In the class containing the
integral conjugate, the real part is strictly positive on the image of
$gK$ in the quotient by the stabilizer of $x_c$. This nonempty open set
has positive measure by `IsCompatible.isOpenPosMeasure`. These facts give
`HeightBlock.PositiveMassSupport`.

In the local family, the rational points are second countable and the
integral subgroup preserves the Lie lattice by `RationalLie.smul_mem_lattice`.
In an ordinary chart the discriminant maps to the product of root values,
which is nonzero by regularity. The normalized square root is therefore
positive. The local Levi block supplies integrability of each density,
so `HeightBlock.mass_re_pos` applies.
