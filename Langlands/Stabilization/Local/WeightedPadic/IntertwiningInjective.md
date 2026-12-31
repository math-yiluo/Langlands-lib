# Unitary parameters and projection to irreducible summands

`StandardChart.unitary_injective` proves injectivity of the compact
numerator at each unitary parameter where its denominator is nonzero,
assuming continuation on a common starting region. The proof uses the
estimate from `IntertwiningBound` on the full unitary parameter group.
It does not require generic irreducibility along a smaller subtorus.

Every nonzero vector in the inducing representation survives a projection
to an irreducible summand. Indeed, the cyclic subrepresentation contains
an atom by finite length. Its invariant orthogonal complement exists by
admissibility and cannot contain the cyclic generator. The projection
onto the atom intertwines the group actions.

The pointwise compact maps of any such intertwiner commute with extension
from the compact picture and with the full domain integral. Multiplying
by both denominators therefore gives a polynomial identity on the common
starting region, hence on the whole parameter group. Apply the inverse
estimate to the projected input. On a dense set of unitary parameters,
this bounds the projected input norm times the absolute value of the
original denominator by a constant times the projected numerator norm.
Both sides are continuous, since evaluation on a single input gives a
finite regular expansion even for an infinite dimensional compact model.
Thus the inequality holds everywhere on the unitary subgroup. Wherever
the original denominator is nonzero, vanishing of the original numerator
forces every such projection of the input to vanish. Apply separation
pointwise to conclude that the input vanishes.
