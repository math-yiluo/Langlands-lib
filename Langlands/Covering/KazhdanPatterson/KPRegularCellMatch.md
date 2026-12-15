# Matching regular elementary tests at diagonal reduction level

Take an odd degree $n$ nonzero in the local field and a tuple $a$ whose
multiplicative valuations are strictly increasing. Write $I$ for the open
compact subgroup reducing to the diagonal, $t$ for the diagonal matrix of
$a$, and $D(x)$ for `kpWeylDiscriminantFactor`. Suppose the local splitting
is defined on a subgroup containing $I$, and denote its image on $I$ by
$\widetilde I$.

`kpRegularCellTest` is the indicator of $ItI$ divided by $D(t)$.
`kpCoveredRegularCellTest` is the indicator of $\widetilde I t^*\widetilde I$
divided by $D(t^n)$. This is the raw indicator before projection onto a
coefficient character. `kpRegularCellMatch` proves `KPStarOrbitalMatch`
for the two tests with arbitrary determinant twist.

The proof uses the description of `kpRegularCell` by conjugates of
valuation-preserving changes of the diagonal. The valuation of each factor
$1-a_i/a_j$ in the discriminant depends only on these valuations, so the
Weyl factor is constant on the cell. The same holds for the powered cell.

In odd degree the exponent $\binom n2$ is a multiple of $n$. Thus the
corrections in the twisted star map vanish and the commutator term in the
power of a product of lifts of commuting elements vanishes as well.
Consequently a diagonal change by units contributes just a power of an
element of $\widetilde I$. Conjugating by the lifted subgroup proves that
the star image of the cell lies in the covering cell. The converse follows
by projection and `pow_mem_kpRegularCell_iff`.

Multiplication by the respective Weyl factors therefore yields the same
indicator pointwise after star pullback. Applying
`kpHeckeIntegralIdentity_of_pointwise` gives the orbital identity.
