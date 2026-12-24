# Finite interpolation by spherical multipliers

The multiplier argument for the decompositions in Arthur, *The Endoscopic
Classification of Representations*, §3.3, (3.3.1)–(3.3.4), requires
separation of finitely many unramified families at a fixed level. This
module constructs the multipliers using the word presentations of
`HeckeDecomposition`. It also extracts sums of coefficients when several
families have the same image.

## Local separation and interpolation

For a local basis test $d$ write $x_d(a)$ for its double-coset eigenvalue
at the family $a$, with the compact subgroup of volume one. For each
place outside the level, `HeckeSpectrum.character` supplies a finite
transversal for every double coset. If all basis tests agree at $a$ and
$b$, their local eigenvalue functions agree at every such place.
`HeckeSpectrum.separates` then gives equality of the family coordinates.
This proves `exists_basis_distinguishing` by contraposition.

`affineMul d r s h` prefixes $d$ to the words of $h$ and scales their
coefficients by $r$, then appends the original words with coefficients
scaled by $s$. The transformation rule follows by induction on the word
sum. At $a$ the result has transform $(r x_d(a)+s)\widehat h(a)$.

To prescribe a value at $a$ and zero on a finite set disjoint from $a$,
start with the constant given by that value on the empty word. For each
point $b$ of the set choose $d$ distinguishing $a$ from $b$ and use the
affine multiplier

$$
\frac{x_d-x_d(b)}{x_d(a)-x_d(b)}.
$$

This kills the value at $b$ while preserving the value at $a$ and every
previous zero. `transform_interpolate` adds such corrections one point
at a time, using the difference between the desired and attained values.

## Extracting a fibre

Suppose `ExpandsAt` holds at the chosen level. For a test $f$, map $q$
on compatible families and value $c$, interpolate the indicator of
$q^{-1}(c)$ on the union of the support of the level coefficients of $f$
and any specified finite set of compatible families. Extend the prescribed
values by zero on incompatible families. By `ExpandsAt.eigen`, convolution
gives a level test $g$ whose coefficient at each family is the old
coefficient times the transform. Its support lies in the original support.
Summing there by `ExpandsAt.total` gives $I(g)$ equal to the coefficient
at $c$ of the pushforward by `Finsupp.mapDomain q`. This is
`ExpandsAt.project`. The extra finite set allows the same test to select
the same fibre in a second expansion.
