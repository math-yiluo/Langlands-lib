# The empty product of Weyl steps

In the reduction of AGIKMS v3, §§2.1–2.3 (pp. 38–42), a representative
can carry the whole inducing parabolic onto the target. The coefficient
of this operation should then match the empty product. The following
derived computation makes both measure and representative conventions
explicit. It applies to a `Conjugator` between the two parabolic data.

The moved radical is the target radical. Thus any two points represent
the same class in the right quotient used for the Weyl integral. With a
probability measure, the integral of the descended function at a section
$f$ and point $x$ is just $f(e^{-1}x)$, where $e$ is the representative.
`Conjugator.eq_left_of_realizes` proves the identity of operators by
uniqueness of the smooth weak integral, using closedness of the source
Levi and smoothness of the inducing representation.

`JacquetCell.pullback` sends the target long representative $w$ to $we$
and the opposite subgroup to its inverse image under conjugation by $e$.
These changes preserve the integration subgroup, so the construction
retains its Haar measure. The source integrand at $f$ is then the target
integrand at the left translate of $f$. Given the Jacquet integral
formulas on these two cells with the same character and inducing form,
`Conjugator.coefficient_one` proves the segment coefficient is $1$.
The formulas and probability normalization are explicit hypotheses.
