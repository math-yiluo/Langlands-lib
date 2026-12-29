# Tame sheets on the marked component

`Langlands.Ngo.Hitchin.markedTameSheets` proves `MarkedTameSheetsStatement`.
It keeps the given torus evaluation, its deck compatibility and its extension
of the regular chart. The six local statements in the implication remain
hypotheses, as does the existence of rotating integral branches at the
specified points.

## A point parameter and a Weyl generator

Fix the models, support, closed exceptional point $y$ and disc in
`SplitComponent.HasTameSheets`. The geometric fibre of the base curve is
smooth, proper and geometrically connected, hence integral.
`SplitComponent.curve` shows that the marked component is a smooth proper
integral curve and that its projection is finite, flat and locally of finite
presentation.
The existence clause of `DiscParameterStatement` gives a loop $u_0$ whose
equation generates the pulled-back point ideal of $y$.

Choose a rotating branch through $y$ once. Write $F$ for its field,
$\sigma$ for its rotation and $h$ for its stabilizer generator. The image
of $\langle h\rangle$ in the semidirect product is the embedded Weyl
inertia subgroup. In `weyl_generator`, injectivity of the Weyl inclusion
therefore gives a generator $\tau$ of that subgroup with
$\tau^{\operatorname{ord}(h)}=1$. The exponent equals $[F:k((t))]$.
The outer factor of the image of $h$ is trivial, so
`cameralRepresentation_pair` gives
$\langle\tau x,\rho(h)n\rangle=\langle x,n\rangle$ for the restricted
cocharacter representation $\rho$. The weight action has the same period
bound by functoriality.

## One lift for all tests

Apply `DiscSheetStatement` to $u_0$ and the chosen branch. This gives the
lift $l$ of $\operatorname{Spec}F$, its map $f$ to the puncture and the
endomorphism $\beta$ inducing $\sigma$ on functions. The map $f$ is fixed
by $\beta$ and $l$ is translated by $h^{-1}$. The parameter has order one
on the identity sheet and order zero on every translate indexed outside
$\langle h\rangle$.

The mark makes the regular open nonempty by `SplitComponent.regular_nonempty`.
The [generic point calculation](TameSheetGeneric.md) puts the field test in
that open. The projection is étale there by `SplitComponent.etale` and the
deck action is transitive by `SplitComponent.torsor`. Apply
`TameBranchExtensionStatement` with the original clopen branch and
$l,f,\beta$. It extends any loop of the neutral fixed model whose character
on this lift satisfies `tameNeutral`.

For the full group, compose `fixedMap` with the fixed group inclusion to
obtain $\kappa$. By `SplitComponent.isChartMap_fixedMap` this is a chart
map. `field_to_disc` verifies the required composite of $f$ with the map
to the disc. `TameSheetCentreStatement` for $l,f,\tau,\sigma$ now gives
sections surjecting onto the rational components and their prescribed
`tameCentre` characters. Finally `fixedInclusion_act` makes $\kappa$
invariant. The [neutrality lemma](TameSheetNeutral.md) applied to this
same map and rotation gives the last test for sections reducing to the
identity component.
