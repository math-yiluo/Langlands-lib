# Locally closed cylinders in affine arc space

Goresky, Kottwitz and MacPherson, *Codimensions of root valuation strata*,
§§5.1–5.2 and 5.5 (pp. 11 and 14 of the supplied preprint), use a finite
truncation to define codimension in a space of arcs. Ngô uses this convention
in *Le lemme fondamental pour les algèbres de Lie*, §5.7, pp. 102–103. This
module states the comparison between levels in the affine case.

## Points and loci

In `Langlands.AffineJet`, `space k J N` is the spectrum of the polynomial
ring over `k` with variables indexed by `J × Fin N`. For finite `J` it is
affine space of dimension $|J|N$. Given a homomorphism of fields $φ:k→K$,
`point φ z` is the kernel of evaluation on a tuple of coefficients `z` over
`K`. This gives a scheme point even when the coordinates are transcendental
over `k`. `projection k J h` for `h : M ≤ N` is induced by including the
variables of degrees below $M$ into the full family at level $N$.

`Realizes S Z` requires the set of arcs `S` over `k` to be saturated at the
level of `Z`. It requires `Z` to be locally closed in that jet scheme and
membership in `S` to be detected by membership of the truncated rational
point in `Z`. This tests the stated equivalence over `k`. Applications to
arcs over a larger field need their own comparison with the locus over `k`.

`arcCodim S` is the infimum of `schemeCodim Z` over all locally closed
realizations at positive levels. It takes the value $\top$ if there is no
such realization. This convention makes the expression total. To use it as
the codimension of a stratum one exhibits a realization. The source in §5.5
uses irreducible loci. The infimum convention also handles reducible loci
by taking the least point codimension.

## Statements

* `JetProjectionStatement` states flatness of the projections for finite `J`,
  compatibility with `project` over extension fields, and equality of the
  codimension of each scheme locus with that of its inverse image. The last
  assertion applies to arbitrary sets of points. The coordinate inclusion is
  a polynomial extension. Flatness gives one inequality on heights and the
  extended prime over each prime has the same height, giving the other.
* `LevelIndependenceStatement` works over an algebraically closed field with
  `J` finite. Given one realization at positive level $M$, it states that
  `arcCodim` equals its scheme codimension and there is exactly one realization
  at every admissible positive level. For $N\ge M$ that locus is the inverse
  image by projection. The geometric reason for uniqueness is that locally
  closed sets in these affine spaces are determined by their rational points.
  For shorter admissible levels the zero section inserting the missing
  coefficients gives a way to recover the locus.
