# Comparison and uniqueness of finite normalizations

`Langlands.AlgebraicGeometry.curveNormalization` proves
[`CurveNormalizationStatement`](CurveNormalization.md) for every reduced
Noetherian scheme $Y$. The argument allows several irreducible components.
Normality means that each local ring is an integrally closed domain.
The result characterizes a given finite map $\xi : Z \to Y$ and makes no
assertion that every such $Y$ admits a finite normalization.

## The two density conditions

Finiteness makes $\xi$ quasi-compact and locally of finite type, so $Z$ is
Noetherian by `stacks_isNoetherian_of_locallyOfFiniteType`. Suppose that
$\xi$ is an isomorphism over a dense open $U$ whose inverse image is dense.
By `genericPoints_mem_dense_open`, $U$ contains the generic points of all
components of $Y$, and $\xi^{-1}(U)$ contains those of $Z$. With both
inclusions, `isBirational_of_isIso_morphismRestrict` gives the bijection on
generic points and the isomorphisms on their stalks. This proves
`IsCurveNormalization.isBirational`.

For the converse in `isCurveNormalization_iff`, both schemes have finitely
many irreducible components. A finite map is integral, and local finite type
and reducedness of $Y$ supply the other hypotheses of
`exists_dense_open_isIso_morphismRestrict_of_isIntegralHom`. For birational
$\xi$ this gives a dense open $U$ of $Y$ over which $\xi$ is an isomorphism.
Every generic point of $Z$ maps to a generic point of $Y$ and hence into
$U$. Thus $\xi^{-1}(U)$ contains a dense set by `genericPoints.closure`.

## Transporting unique lifts

For `IsCurveNormalization.existsUnique_lift`, every open of $Y$ and its
inverse image in $Z$ have finitely many irreducible components by
Noetherianity. Birationality restricts to these opens by
`IsBirational.morphismRestrict`. Since $Z$ is normal and $\xi$ integral,
`Scheme.exists_iso_normalizationScheme_of_isIntegralHom_of_isBirational`
gives an isomorphism $e : Z \simeq Y^\nu$ with $\nu \circ e = \xi$, where
$\nu$ is `Y.stacksNormalization`.

For a normal scheme $T$ and $f : T \to Y$ carrying component generic points
to component generic points, `Scheme.existsUnique_lift_normalization` gives a
unique lift $g : T \to Y^\nu$. The required lift is $e^{-1} \circ g$.
Composing any other lift with $e$ gives $g$ by uniqueness, so cancelling
$e$ proves equality. This step needs no Noetherian hypothesis on $T$.

## Uniqueness over the target

Given a second normalization $\xi' : Z' \to Y$, birationality gives the
generic-point condition for both structure maps. In
`IsCurveNormalization.existsUnique_iso` lifting each through the other
gives maps $a : Z \to Z'$ and $b : Z' \to Z$. The composite $b \circ a$
and the identity both lift $\xi$ through itself, so they agree. The same
argument gives $a \circ b = 1_{Z'}$. Every isomorphism over $Y$ has forward
map $a$ by uniqueness of the lift through $\xi'$, and `Iso.ext` concludes.
