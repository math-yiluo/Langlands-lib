# Coordinates on the space of sections and evaluation at a rational mark

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), uses surjectivity of linear evaluation at infinity
in the proof of Lemma 5.3.2, p. 94, citing Lemma 4.7.2, pp. 64–65.
The latter treats restriction to the first infinitesimal neighbourhood
of a geometric point. The construction here explains the geometry of that
linear evaluation at a rational point over any field, before the base change
to the toral fibre. In particular it gives geometric irreducibility of the
fibres. The coordinates are derived from linear algebra and base change.

## The two charts

Write $B=\operatorname{Spec} k$. Let $X$ be proper over $B$ with a section
$x$ of its structure map. Suppose that `LinearStructure C E` identifies maps
over $X$ into $C$ with tuples of sections of the pulled back modules $E_i$.
Let $e$ be the given isomorphism identifying the functor represented by $A$
over $B$ with the functor of sections of $C$ over $X$.

For each $i$, `restrict` is the linear map
$$
H^0(X,E_i)\longrightarrow H^0(B,x^*E_i).
$$
An `Adapted` choice consists of a basis of the source indexed by
$K_i\sqcup J_i$ and a basis of the target indexed by $J_i$. The first
block maps to zero and the second block maps to the target basis in order.
For a surjection with finite dimensional source, `adapted` constructs such
bases by splitting the map and taking the product of a kernel basis and a
target basis.

Let $P_2$ be affine space over $B$ with coordinates indexed by
$\coprod_i J_i$, and $P_1$ affine space over $P_2$ with additional coordinates
indexed by $\coprod_i K_i$. The projection is `forgetKernel`.

* `sourceChart` maps $P_1$ to $A$. On $X\times_B P_1$ it forms the linear
  combinations of the pulled back source bases with the universal coordinate
  functions as coefficients. The equivalence `sections` uses $e$ and the
  linear structure to classify this family.
* `targetChart` maps $P_2$ to $C_x$. Its combinations use the second block
  of source vectors pulled back along $P_2\to B\xrightarrow{x} X$.
  The equivalence `values` identifies the resulting tuple with a map to
  the fibre by the pullback adjunction and the linear structure.

The lemma `values_ev` computes evaluation of the specified universal section
on any test scheme as pullback along the graph of the constant mark.
Pullback respects the combinations, and `combination_at_mark` discards the
first block since each of its vectors pulls back to zero. Thus `chart_square`
gives the equality
$$
\operatorname{ev}_x\circ\mathrm{sourceChart}
  =\mathrm{targetChart}\circ\mathrm{forgetKernel}.
$$

## Why the charts are isomorphisms

Assume that the $E_i$ are quasi-coherent. For an affine test
$T=\operatorname{Spec}R$ over $B$, flatness of $R$ over $k$ gives the
degree-zero base change isomorphism by
`CechResolution.isIso_scalarBaseChangeMap_quasicoherent` and
`scalarBaseChangeMap_zero`. It carries $1\otimes b$ to the pullback of
$b$. Consequently `combination_spec` identifies the formula for a family
with expansion in the scalar extension of the chosen basis.
`combination_bijective` transports this calculation along the canonical
isomorphism of an affine test with the spectrum of its global functions.
For the fibre, `fibreCombination_bijective` applies the calculation to
$x^*E_i$ on $B$ and uses compatibility with composite pullback to replace
target basis vectors by their lifts.

Both charts therefore induce bijections on affine tests. The sheaf criterion
`LineHom.isIso_of_bijective_affine` and reflection of isomorphisms by
`schemeYoneda` give `sourceChart_isIso` and `targetChart_isIso`.
For finite $I$ the projection is a finite dimensional relative affine space.
`geometry` transfers smoothness, surjectivity and geometric irreducibility
of the fibres across the two isomorphisms.

## From interpolation to geometry

`of_surjective` assumes a finite family of quasi-coherent $E_i$ with finite
modules of sections on affines and surjectivity of restriction of sections
of $C$ to $x$. Proper coherent cohomology gives finite dimensional global
sections in degree zero. To obtain surjectivity for each individual module,
`restrict_surjective` extends a tuple supported in that component, then
uses naturality of the linear structure and pullback along the identity.
This supplies the adapted bases for the construction.

Finally `of_firstJet` proves the implication from `FirstJetStatement` to
`PointEvaluationStatement`. The mark is a closed immersion since it is a
section of a separated morphism. Its source has length one. Applying the
interpolation hypothesis there gives the required surjectivity, and
`coherent_twist` supplies the module hypotheses for each finite rank locally
free summand twisted by the indicated tensor power of the line bundle.
