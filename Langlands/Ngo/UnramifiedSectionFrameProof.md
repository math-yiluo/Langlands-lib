# Projection of an unramified section

`Langlands.Ngo.unramifiedSectionFrame` proves
[`UnramifiedSectionFrameStatement`](UnramifiedSectionFrame.md). Let $U$ be
the inertia fixed field in $F^{\mathrm{sep}}$, let $R$ be its valuation ring,
and write $d$ for the composite
$$
\operatorname{Spec} F^{\mathrm{sep}}\longrightarrow
\operatorname{Spec} U\longrightarrow\operatorname{Spec} R.
$$
For the given affine smooth Kostant centralizer and integral parameter,
the theorem compares two ways to restrict a section over $R$ to this
geometric generic point.

## Projection to the centralizer

The lemma `extend_projection` treats an arbitrary integral model $N$.
Evaluating the section on the generic fibre gives a point with coefficients
in $U$. Extending to $F^{\mathrm{sep}}$ precomposes its underlying map with
the first arrow of $d$. After applying the inverse generic isomorphism of
$N$, `IntegralModel.baseChangeGenericIso_hom_fst` identifies the projection
to $N$ with the composite of the projections through the model over $R$.
The first projection of the pullback lift in `integralPointMap` leaves the
original section restricted along $d$.

Now take $N$ to be `K.sectionModel`. Its generic isomorphism is the
comparison of pullbacks followed by `K.torus`. Use the inverse of
`K.unramifiedSectionIso` to turn $z$ into a point of the model over $R$.
Project the lemma’s equality to the centralizer. `Descent.pullbackComparison_inv_fst` reduces
the successive projections on each side to the projection of a single
pullback. Thus, undoing `K.torus` on the extended point gives a projection
$y$ with underlying map $y_{\mathrm{left}}=x_{\mathrm{left}}\circ d$,
where $x$ is the projection of $z$.

## Projection in an outer frame

By `Cameral.Fibre.point_left`, forgetting the stabilizer condition preserves
this equality of underlying maps. For every outer frame $t$ over $R$,
`splitGroupFrame_natural` carries the restriction of the split group element
in frame $t$ to the restriction of the twisted group element. Applying the
inverse frame equivalence for `ρ.F.map d.op t` gives the second formula.

This calculation connects the outer trivialization on the disc with the
geometric generic point used by Ngô,
[*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Publ. Math. IHÉS **111** (2010), §3.9, p. 50. It supplies a restriction
identity for the comparison of integral representatives in Proposition
3.9.7, p. 53. The component quotient also occurs in the proof of Proposition
8.2.7, p. 147. The two projection identities require no choice of a central
representative.
