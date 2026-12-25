# Proof of the ramified transformation in the adjoint torus

`Langlands.Endoscopy.Weighted.diagramRamifiedLie` proves
[`DiagramRamifiedLieStatement`](DiagramRamifiedLie.md), the character argument
on the Lie side of Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.4, p. 155. The proof assembles results already in the Library: the
[finite unramified stage](LiePinnedUnramified.md) of the pinned torus model, the
[standard face in the adjoint group](DiagramAdjointFace.md), the
[integral torus action on the covering Levi](DiagramLieCoverIntegral.md) and the
[conjugation and row results in the ambient Lie algebra](DiagramLieAmbient.md).
The proof module imports only the statement module.

## The unramified field

Equip $F$ with the norm `localNormedField F`. For the given closed model
`B : LiePinnedModel N H₀` of the pinned torus of $N$, the unramified field is
`B.splittingField`. It is a finite Galois subfield of the separable closure, and
`B.splittingField_le` places it in the inertia fixed field.

## A finite stage

Let $L$ be a finite Galois intermediate field containing `B.splittingField`
(hypothesis `hL`), with the spectral norm over $F$. Its local-field realization
is `O := LocalField.canonicalTopologicalData F L`. The required agreement of the
norm comparison on $F$ with the valuative relation of $F$ is
`localNormedField_le` followed by `(ValuativeRel.valuation F).vle_iff_le`. With
this realization, `I := B.integral L O hL` provides the integral coordinates of
the pinned torus of $N$ at $L$.

The covering Levi is `V := A₀.cover D₀ hc`. The dominance hypothesis on $\nu$
yields its face `A₀.face D₀ hc hd : V.Face`, which exhibits the covering subgroup
as the preimage of a cocharacter centralizer of $N$. The schemes underlying
$M$ and $N$ are affine by `isAffine_of_isAffineHom`, since the structure
morphisms of the groups of a `DiagramPinned` are affine.

## Ramification

Choose $\tau$ in separable inertia whose star action on the barred pinning $H$
is nontrivial. By `LiePinnedModel.mem_inertia_iff_restrict`, the restriction
$\tau|_L$ lies in the inertia subgroup of `Gal(L/F)` computed from `O`. The
hypothesis equating the barred based action `J.b` on restrictions with the star
action of $H$ shows that `J.b` is nontrivial at $\tau|_L$. By
`J.barredInertia_ne_one_iff`, `J.barredInertia O ≠ 1`.

## The character and the transformation

Take $\chi$ := `m.coverTorusCharacter c q h J Z V.levi I`. The first-root
hypothesis and the nontrivial barred inertia give $\chi \ne 1$ by
`m.coverTorusCharacter_ne_one`.

Let $g$ be a rational point of the pinned torus of $N$ that is integral in
`H₀`, and let $Y$ be a rational Lie vector of $M$. Write $\delta$ for the
differential `V.differential`. By `m.differential_torusConjugation`, the vector
$Y' = e_g Y$, with $e_g$ = `m.coverTorusConjugation c q h J Z V.levi I g`,
satisfies $g \cdot \delta(Y) = \delta(Y')$. By `m.ambient_conjugation_iff`,
every $Y'$ with this property equals $e_g Y$, which proves uniqueness. For
$Y, Y'$ with $g \cdot \delta(Y) = \delta(Y')$,
`m.ambient_transformation` gives both $d(Y') = \chi(g)\,d(Y)$ and
$d(Y) = \chi(g)^{-1} d(Y')$ for the pinned orbit factor $d$ =
`(m.pinnedOrbit c q h J Z).rationalFactor`.

## The cancellation criterion

Assume the reference vector $X$ lies in the stable toral class of
`m.coverPoint`. Take a weighted sum `W` with measures, a map `f` whose values at
the points of `W` represent the rational orbits in that class, a scalar, an
element $g$ with $\chi(g) \ne 1$, and transports of the weighted terms for the
pairs whose images correspond under $g$ up to `V.rationalImage`. Then
`m.ambient_row_cancels` gives cancellation of
`(m.pinnedOrbit c q h J Z).row W meas f a`. By definition of
`LieOrbitFactor.row`, this row is the row
`LieDescentRow.mk W meas (fun r => d (f (W.point r))) a` of the statement.
