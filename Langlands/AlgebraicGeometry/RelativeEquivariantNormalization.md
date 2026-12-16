# Simultaneous normalizations with a relative group action

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), pp. 92–94, §§5.2–5.3, considers simultaneous normalizations
compatible with the Weyl action on the cameral cover. The Weyl group can
be twisted on the curve. The following formulation abstracts the geometry
of that case.

In `Langlands.AlgebraicGeometry.RelativeEquivariantNormalizationStatement`,
the base $A$ is Noetherian. The condition `IsGenericallyEtaleCurveCover`
on $Y\xrightarrow{q} X\xrightarrow{x} A$ requires a smooth projective
curve family with nonempty geometrically connected fibres of pure dimension
one and a finite flat surjective cover. The cover is étale over an open
of $X$ dense in every fibre of $x$. A finite étale group scheme $W/X$
acts on $Y$ over $X$.

Over $S\to A$, a `RelativeEquivariantNormalization` consists of a
simultaneous normalization $Z\to Y\times_A S$ in the sense of
`NormalizationFamily` and an action of $W$ over $X$ on $Z$. The action
preserves the map to $S$ and makes the map to $Y$ equivariant. These
conditions and equivariance of cartesian arrows are tested on all schemes
over $X$. This allows changes of the group with the curve point.

The assertion asks for a separated finite type scheme $B\to A$, bijective
on points valued in every algebraically closed field, carrying a universal
object. Every map $S\to B$ admits a cartesian pullback of the object.
For any object over $S\to A$ there is a unique pair consisting of its
classifying map $S\to B$ over $A$ and an equivariant cartesian map to the
universal object. No Noetherian condition is imposed on $S$.

One route to the relative assertion uses ordinary normalization moduli
for both $Y$ and $W\times_X Y$. The second cover is again finite flat
and generically étale. On the ordinary parameter space for $Y$ compare
the classifying maps for the normalization pulled back along the second
projection and its transform under $(w,y)\mapsto(w,wy)$. Separatedness
makes their equalizer closed. Uniqueness of comparison maps would give
the action laws by comparison over $W\times_X W\times_X Y$. The
geometric point comparison uses compatibility of normalization with étale
pullback.
