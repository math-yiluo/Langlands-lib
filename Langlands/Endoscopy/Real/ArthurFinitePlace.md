# The finite-centralizer case at an auxiliary place

In the proof of Lemma E.3.1, Atobe, Gan, Ichino, Kaletha, Mínguez and Shin
apply Arthur's condition (ii) away from the real places. This module states
two intermediate results for that step. It gives a coordinate model of the
input and makes no assertion that a globalization or a local correspondence
realizing it exists. Names are in `Langlands.Endoscopy.Real` and its namespace
`ArthurPlace`.

## Two multiplicities

`Localization C φ N` concerns a generic formal sum of degree $N$ in
[`Parameter.GlobalGL`](../Parameter/GlobalGL.md). Each global block is
self-dual. For Arthur use ordinary duality on `C`. Write the sum as
$\sum_i \ell_i\phi_i$ with distinct global blocks and $\ell_i>0$. The
product application uses multiplicity one. Allowing repetitions makes the
scope of Proposition 6.3.1(ii) explicit.

* `K` is a nonarchimedean local field of characteristic zero. At an actual
  place take `W` to be its Weil group and `ab` the map to $K^\times$ induced
  by inverse local reciprocity in the Artin convention. Only a surjective
  homomorphism is required in this model. One must supply the Weil and
  reciprocity identifications and the local GL component map in applications.
* `DiagonalBlock` asks for a representative in the given local conjugacy
  class whose diagonal consists of the continuous quasicharacters
  $\chi_j\circ\mathrm{ab}$ of the Weil coordinate. The Deligne factor acts
  trivially and the Arthur dimension is one. No boundedness of the
  quasicharacters is imposed.
* `expand` takes the multiset union of the entries of the localized blocks.
  `full` identifies the coordinates with the expansion of `localize components φ`,
  retaining all $\ell_i$ copies. `once` removes repetitions **before**
  localization. The bound `sparse` counts ramified occurrences in the
  expansion of $\sum_i\phi_{i,v}$. Thus if different global blocks both
  yield the same ramified character, they already contribute twice to this
  count. A ramified entry in a single block of global multiplicity two
  contributes once to this count and twice to the full expansion.
  `Ramified` means nontrivial on the kernel of the valuation on $K^\times$.

## Adapted coordinates and the centralizer

`Coordinates` supplies a basis of the standard complex representation with
orthogonal and symplectic parts as in Arthur §1.2. Write $p$ for `mate`.
On basis vectors the Gram matrix has $B_{i,p(i)}=w_i\ne0$ and all other
entries in row $i$ zero. The involution $p$ preserves the part, pairs inverse
characters and has $w_{p(i)}=w_i$ on the orthogonal part and $w_{p(i)}=-w_i$
on the symplectic part. The diagonal action preserves this nonsingular form.
The coordinates are an additional choice. To realize them, pair the spaces
of non-self-dual inverse characters by dual bases. On a self-dual character
space use symplectic pairs or, for a symmetric form over $\mathbb C$,
hyperbolic pairs with at most one remaining line. `maximal` requires only
that two remaining lines of the same character coincide. Repetitions on
paired coordinates are allowed. Existence of such bases for a supplied
parameter lies outside these statements.

`Coordinates.Centralizer` consists of matrices preserving the two parts and
$B$, with determinant one, commuting with every diagonal `image x`.
The symplectic block has determinant one, so the determinant restriction
is precisely special orthogonality on the other block. In the orthogonal
part the *image* itself may have determinant $-1$, as allowed by the
L-embedding. Surjectivity of `ab` allows the commutation test on all of
$K^\times$. Finiteness means finiteness of this group itself, before taking
components or dividing by a central torus.

## Targets

`ArthurCharacterBoundStatement` asks for $N\le3$ for any injective list
indexed by `Fin N` of characters of square one belonging to a sparse
multiset. The local reason is that an unramified character of square one is
determined by its value $\pm1$ on a uniformizer. At most one further
character can occur. This argument includes residue characteristic two.

`ArthurFinitePlaceStatement` uses that counting statement. For $1<N$ and
finite centralizer it asks for `Residual` and $N=2$ or $N=3$. Indeed a
nontrivial pair would give the infinite family of diagonal centralizing
isometries with entries $t,t^{-1}$ there and one elsewhere. Thus all
coordinates must be fixed, hence orthogonal, distinct by maximality and of
square one by duality. Every entry of the full expansion occurs in the
subparameter, as removing duplicate global blocks preserves membership.
This explains the reduction to the counting statement. In particular a
positive symplectic part in a genuine mixed datum forces the other branch,
descent. The residual datum is simple even though the parameter has more
than one simple constituent.

These are derived proposition definitions. They isolate the reasoning on
Arthur p. 358 without using the assertion of Lemma 6.6.3. They do not
include the twisted character identity.

## Sources

* J. Arthur, *The Endoscopic Classification of Representations. Orthogonal
  and Symplectic Groups* (2013), `arthur-2013-endoscopic-classification`,
  SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
  See p. 1 for the fields, §1.2 pp. 7–11 for the two parts and the standard
  image, §6.3 pp. 319–323, especially Proposition 6.3.1(ii) p. 321 and its
  explanation p. 323, and §6.6 pp. 355–358, especially the hypotheses of
  Lemma 6.6.2 and the finite-place paragraph of the proof of Lemma 6.6.3.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3,
  `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
  Appendix E.3 pp. 197–199, especially the transition from p. 198 to p. 199.
