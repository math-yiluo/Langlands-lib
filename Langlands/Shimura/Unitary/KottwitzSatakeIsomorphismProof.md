# The Satake isomorphism at the hyperspecial levels

`Langlands.Shimura.KottwitzLocal.satakeIsomorphism` proves
`SatakeIsomorphismStatement` for the supplied Iwasawa exponents at the
base chart level and the integral levels of all Frobenius extensions.
Its conclusions are preservation of one and multiplication,
injectivity, and equality of the range with `rationalSatakeImage`.

The geometric chart identifies the scalar extension of the algebra with
a finite product of matrix algebras. Finite generation descends along
this faithfully flat field extension. For the scalar towers in the
auxiliary results, the proof uses the action of the totally real field
through the CM field. The involution is linear for this action because
it acts on the CM center by conjugation. The rational involution and the
chart coordinates have the same underlying maps, so the supplied
Iwasawa exponents and the associated transform carry over to this chart.

`isSatakeIsomorphism_of_cartanDatum` assembles three ingredients.

- `satakeRingHom` uses the Iwasawa decomposition to group the coset sums
  in the convolution formula. The normalization is multiplicative in
  the cocharacter. The resulting ring homomorphism gives the unit and
  multiplication laws for `satakeTransform`.
- The Iwasawa cocharacters are fixed by the relevant Frobenius power.
  Each normalized coefficient is a rational sum times the normalization
  factor. To prove Weyl invariance, the regular diagonal orbital sum is
  compared on two conjugate diagonal points via an integral Weyl lift.
  The modulus of the unipotent displacement accounts for the change in
  the normalization factor. This gives containment in the required
  image at both levels.
- The base chart Cartan decomposition gives the base Cartan datum.
  Over the extension, integral matrix operations at a label are
  transported over its Galois orbit and its conjugate orbit, then
  descended to level elements. This gives geometric diagonalization
  and hence the extension Cartan datum. Iwasawa normalization and
  integral Weyl lifts give representatives with dominant fixed
  cocharacters. The minor bounds make the unnormalized coefficients
  triangular with nonzero leading coefficients. The Cartan argument
  yields injectivity and realizes every finitely supported rational
  family on the dominant fixed cocharacters. The normalization factors
  are nonzero, and the support and Weyl invariance show that the
  dominant coefficients determine the entire image function.

The normalization, regular diagonal comparison, and triangular step
correspond to Cartier, *Representations of \(p\)-adic groups: a survey*,
Corvallis Part I (1979), §4.2, printed pp. 146–148. Borel, *Automorphic
L-functions*, Corvallis Part II (1979), §§6.1 and 7.1, printed pp. 35
and 38–39, describes the fixed Weyl group and the unramified Satake
isomorphism.
