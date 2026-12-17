# The pointed Hitchin base at a rational mark

The argument follows Ngô Bảo Châu, *Le lemme fondamental pour les algèbres
de Lie*, Publ. Math. IHÉS **111** (2010), §5.3.1 and Lemma 5.3.2,
pp. 93–94. The marked point is rational over the ground field $k$. Write
$T_x$ and $C_x$ for the toral and characteristic fibres. In the pullback
square used here the bottom row is evaluation $A\to C_x$ on the entire
space of sections. The upper right corner is the open $V\subset T_x$
lying over the regular semisimple locus. This puts the regularity condition
on the toral side of the square.

## Coordinates on the toral fibre

`MarkedFibre.exists_affineSpaceIso` identifies the fibre of any scheme
with `HasSplitPresentation` at a field-valued point with a finite-dimensional
affine space over that field. For a summand $E_i\otimes D^{\otimes w_i}$,
`pullbackFiniteLocalBasisRank` preserves the local rank of $E_i$. A free
chart containing the unique point of $\operatorname{Spec} k$ covers it.
The pulled-back tensor power is a line bundle, hence trivial by
`fieldLineBundleTriviality`. The pullback comparison for tensor products
then gives a finite frame for the twisted summand. This step works for
rank zero too and requires no choice of a common splitting cover.

For each test scheme $Z$ over $k$, the pullback adjunction and
`LinearStructure` identify maps $Z\to T_x$ over $k$ with families of
sections of the summands pulled back to $Z$. Pulling back each frame
gives a basis of these sections over $\Gamma(Z,\mathcal O_Z)$. To check
composition of the restriction maps for one component, the proof embeds
its section in a family with all other components zero and uses naturality
of `LinearStructure` twice. Restriction is semilinear for pullback of
functions and preserves the chosen basis vectors, so each coordinate
pulls back as a function. Collecting the coordinates gives a natural
bijection with tuples of functions indexed by the disjoint union of the
finite frame indices.

The coordinates of the identity of $T_x$ define the forward morphism to
affine space. The universal coordinate functions on affine space define
the inverse by the same bijection. Naturality proves the two inverse
identities. `MarkedFibre.geometry` transfers smoothness and geometric
irreducibility of affine space along this isomorphism.

## The regular open and evaluation

`regularToralFibre_surjective` works over a general ground scheme $B$.
Pull back the regular open over $X$ along the mark $B\to X$, then pull
back $T\to C$ to that scheme. Both projections are surjective by base
change. Their composite factors on points through $V$, by the pullback
equations, so $V\to B$ is surjective. In particular the proof does not
assume that $V$ has a $k$-rational point.

`pointedIrreducible` proves `PointedIrreducibleStatement`. Using
$\deg D>2g$ and the split presentation of $C$,
[`pointEvaluation_proof`](PointEvaluationProof.md) shows that evaluation
for the specified representing isomorphism is smooth with geometrically
irreducible fibres. The equality `evaluateAtMark_left` identifies
this evaluation with the bottom map in the pointed square. We apply
[`pointedEvaluation`](PointedEvaluationProof.md) with these properties,
`MarkedFibre.geometry` for $T$, and surjectivity of
$V\to\operatorname{Spec} k$. It follows that the pointed Hitchin base is
smooth and geometrically irreducible over $k$.
