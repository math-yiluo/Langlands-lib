# Unit comparison for the shifted middle block

`Langlands.Endoscopy.CoTempered.mixedMiddleFactors` proves
`MixedMiddleFactorsStatement`. This is the scalar comparison in the proof of
Proposition 4.5.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, p. 96, where the authors use Lemma 1.7.3, p. 26. The
polynomial proof here establishes the unit assertion directly and does not
determine the sign of its value.

Extract the three standalone L-parameters and their Artin-normalized images
from `ArthurRow.parameter`. Call the parameters of the swapped base,
complement and distinguished rows $R,P,Q$. The twist operators of the latter
two rows, via `twistEquiv`, identify the pinned pullbacks with the original
representations in reversed order. `Realizes.trans` transports the image
certificates along these equivalences and `Realizes.irred_adm` gives the
hypotheses needed for the reference factors.

By `Realizes.pair` the fine and coarse inversion polynomials are the geometric
Euler polynomials of $R^\vee\otimes P$ and $Q^\vee\otimes P$, respectively.
The constant coefficient of each is one. `MiddleTrace.comparison` gives the
half-shift and the reversal formula by using the shape and parity assumptions
on the original rows. `MiddleInversions.unit` then expands the actual inversion
products and applies `MiddleUnit.compare`. Its two regular functions are
nonzero at the origin and satisfy the cleared identity on a nonempty open set
where the refined numerator is nonzero.

The argument keeps all epsilon monomials as regular units. It uses the pair
L-factor and dual compatibility of the full correspondence, without requiring
an evaluation of the epsilon constants or the auxiliary self-dual measure in
the gamma-factor formulation.
