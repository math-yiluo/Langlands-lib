# Components of the completed Picard quotient

Let $M$ be a smooth affine model of a torus $T/F$ with geometrically
connected fibres. Let $D$ be a smooth model realizing the bounded subgroup
over the maximal unramified extension $U$ and let $D^0$ be its relative
identity component. Write $L$ for the completion of $U$ and $I$ for inertia.
For $P=M(\mathcal O_L)\backslash T(L)$ and geometric Frobenius $s$ on $P$,
`CompletedComponentStatement` constructs the map
$$
q:P\longrightarrow T(L)/D^0(\mathcal O_L)\xrightarrow{\sim} X_*(T)_I.
$$
The first arrow is `neutralProjection`. In particular the kernel is the
image of $D^0(\mathcal O_L)$ in $P$.

For any given comparison of inertia-fixed points with completed points
satisfying `IsCompletedPointMap`, the composite satisfies
`IsKottwitzComponentMap`. This expresses the Kottwitz formula on points
defined over $U$ using the same cocharacter representative in both
presentations of inertia coinvariants. The map is surjective and intertwines
$s$ with the action of the chosen geometric Frobenius lift on inertia
coinvariants. For every $n>0$ and $k\in\ker q$ there is $d\in\ker q$
with $d\,s^n(d)^{-1}=k$.

This derived comparison combines the torus quotient of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Lemma 3.9.4 (printed p. 51), with
the Lang argument in the setting of Lemma 8.2.4 (printed p. 143). It
provides the component and Lang hypotheses for passage to twisted classes.
Character normalization on those classes is a separate calculation.
