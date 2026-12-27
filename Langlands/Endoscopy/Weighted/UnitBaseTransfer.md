# Transfer of base counts on the unit locus

For a local Lie family `U` with Levi roots $M$, `U.unitBaseLocus` consists
of integral regular parameters $b$ for which the rational Lie discriminant
of `U.y b` in the Levi has order zero. For any toral representative $Z$ of
$b$, `mem_unitBaseLocus_iff` identifies this with integrality of $b$ and
valuation zero for every $Z(\alpha_i)$ with $i\in M$. Indeed, diagonalizing
`U.y b` computes the discriminant over the separable closure as the product
of those values. Integrality makes their valuations nonnegative, so if the
product has order zero each factor does. The converse follows from the
same discriminant computation.

Assume the local field has prime characteristic $p$ prime to the order of
the ambient Weyl group, $M$ is closed under its root reflections, and `U`
is integral. On the unit locus, `integralOrbit_of_unit` applies pinned
unramified diagonalization with `unitSteps_le`. The diagonalization gives
the unit discriminant needed by `integralOrbit_of_unramified`. For any
toral Levi model the distinguished rational orbit then meets the lattice,
the integral points of the geometric class form one orbit under the
integral Levi, and compact subgroups stabilizing such points lie in that
integral Levi. Taking a toral model from the integral pinning gives
`singleBaseOrbit_of_unit` in the base cell. With standard measures,
`baseCount_of_mem_unitBaseLocus` evaluates the base count for any class
weight at the distinguished class.

For root induction with endoscopic Levi roots $S\subseteq M$,
`RootInduction.countTransfer_of_unit` takes normalized local realizations
on both sides, a regular integral parameter for $S$, and a representative
$Z$ whose product over $M$ has valuation zero. It proves `CountTransfer`
with exponent zero. The projected parameter has the same toral
representative. The induced base datum has all its roots in its Levi, and
its Weyl order divides the ambient Weyl order by the quotient chart.
Restriction of $Z$ to its lattice preserves the unit condition by the
root correspondence. Thus `countTransfer_of_single` applies. The stable
count is one and so is the original count, since the local character is
one on the distinguished class.

This is the base count comparison at orders $(0,0)$ in the local argument
of Halleck-Dubé, Lemmas 16.17 and 16.22, pp. 155–160. The criterion and
proof via the pinned unramified diagonalizer are internal derivations.
