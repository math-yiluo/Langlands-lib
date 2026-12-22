# Positive normalization one rational class at a time

The value `LieSumData.positiveValue` is a sum of terms `positiveTerm`.
For a rational class $c$ with stabilizer $H$, let $P$ consist of the elements
of $H$ whose successive residue-characteristic powers converge to the identity.
The term is the product of the stabilizer mass of $P$ with the weighted unit
integral for the compatible quotient measure, including its discriminant factor.

## Dependence on measures

In a Hausdorff second countable ambient group, `positiveTerm_eq` proves that
this product is independent of the choice of compatible measures for a fixed
ambient Haar measure. The stabilizer is closed, locally compact and second
countable. Uniqueness of Haar measure supplies a positive scalar $a$ relating
the two stabilizer measures. The compatibility identity then gives a factor
$a^{-1}$ on the quotient measures. The corresponding factors in the mass
and the integral cancel. Summing gives `positiveValue_eq_of_measures`, with
no uniformity required of the scalars across the rational classes.

## Computing the term from standard measures

Suppose a torus $T$ has a topological group isomorphism from its rational
points to $H$. Under the inverse map, $P$ is the preimage of the torus
positive subgroup by continuity and compatibility with powers. The largest
compact subgroup of $H$ is the preimage of the torus maximal compact subgroup,
by maximality on both sides. Transport the standard stabilizer Haar measure
to the torus. Its maximal compact subgroup has mass one, so the relative
index formula gives the positive subgroup mass as the reciprocal of
`LieSumData.compactOrder`. This is `standard_positive_mass`.

For a local Lie family, `LocalOrbit.ambient_stabilizer` supplies the required
isomorphism from the torus representing the Levi centralizer of the chosen
representative. Thus `LocalLieFamily.positiveTerm_eq_standard` gives the
standard unit term divided by the compact order of this particular torus.
This calculation allows a separate identifying torus for every class.
