# Descent of the torus isomorphism for an ordinary Lie image

Let $F$ have characteristic zero and let $K$ be an algebraic closure. For an
ordinary context $C$ with `HasPinnedDualGroups`, the theorem
`nonempty_imageAt_of_mem_toralTargets` constructs a direct admissible image
of $y$ at every rational point $x$ of its ambient toral target locus.
Together with `ImageAt.mem_toralTargets` this gives both implications on
ordinary rows. The construction uses the pinned dual groups to compare the
Galois actions and requires no ellipticity hypothesis.

## Descent on actual characters

For an isomorphism $b:U_K\to V_K$, `ChartEquivariant` means that pullback
of characters commutes with Galois. When $K/F$ is Galois, the groups are
affine and $V_K$ is a split torus, `ChartEquivariant.descend` obtains a
rational isomorphism with geometric map $b$. The calculation
`galoisHomTransport_eq` tests compatibility with canonical transport on
characters. Cancelling the canonical change of base gives the hypothesis of
`Descent.GaloisHom.exists_hom` for the underlying group maps. The extension
is faithfully flat and quasi-compact, so `isIso_of_baseChange` reflects
invertibility. This argument also applies to infinite Galois extensions.

## Comparing the two charts

Choose the endoscopic toral point $Y$ witnessing membership in the target
locus and write $X=C.\mathrm{ambientCoordinates}(Y)$. Regularity of $X$
implies regularity of $Y$ by the root correspondence. Construct charts $A$
and $B$ for the two rational points by `OrdinaryToralChart.nonempty`.
Choose an isomorphism $a$ of the pinned tori inducing $C.\mathrm{ell}$ and
transport it to the chart tori by `throughCharts`.

For each Galois automorphism, `weyl_eval` supplies the two Weyl corrections.
`HasPinnedDualGroups.exists_lift` and rationality of the splittings give a
lift of the pinned endoscopic action to a Weyl translate of the ambient
action. `exists_weyl_transpose` also lifts the endoscopic Weyl correction.
Both the resulting action and the actual ambient chart action have the
same evaluation under $X$. Their Weyl parts thus agree on characters by
`toralRegular_free`, since the ambient Weyl order is a unit in $K$. This
proves equivariance on the chart characters and permits descent.

Finally the transpose of $C.\mathrm{ell}$ computes pullback along $a$.
Evaluating on all characters and using `coord_injective` shows that the
geometric chart points match. `RegularChart.point_of_geometricPoint`
reflects this equality over $F$ by injectivity of scalar extension on Lie
vectors. The square `throughCharts_comp` gives admissibility on
cocharacters, completing the construction of `ImageAt`.
