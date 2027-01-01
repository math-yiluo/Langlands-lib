# The connected multiplier in the archimedean sign pairing

Langlands and Shelstad, *On the definition of transfer factors* (1987),
§1.2(iii), allow a multiplier in the identity component of the centralizer
of the endoscopic extension. For the comparison of §4.4 the lemmas in
`Arch.Weil.LS` treat a change $s_E=z s_D$ with the extension unchanged,
where $z$ belongs to this component $C$. In particular the relative
pairing of §3.7 must be compared on a single quotient torus.

## Coordinates on a choice of torus

For a choice $c$ with torus $T$, `Coordinates D c t` says that the family
$t:C\to\operatorname{Hom}(Y(T),\mathbb C^\times)$ maps back to the given
matrices under the chosen dual torus embedding, takes Galois-fixed values,
is continuous at every lattice coordinate and takes the identity to one.
`family` and `exists_coordinates` construct such a family.

The multiplier commutes with the endoscopic torus. The ambient splitting
therefore places it in the dual torus. The endoscopic Tits representatives
combined with the Weil section belong to the extension, so commutation
also gives invariance under the Weil action. Density supplies Galois
invariance. Diagonalizing the pinned torus gives continuity on the matrix
weights. These generate the whole lattice because a nontrivial character
of the quotient by their span would contradict injectivity of the torus
embedding. The lattice elements with continuous evaluation form a subgroup,
so all coordinates are continuous.

`pinned` shows that the resulting character, read on the pinned endoscopic
torus, maps to the same matrix for every allowed conjugating isomorphism.
Indeed it kills the endoscopic coroots by commutation with root groups,
and changing the isomorphism changes a cocharacter by an element of their
integral span.

## The sign values

`pairing_mul` uses `Arch.torusDuality` to express the sign pairing through
the component of the fixed dual point. Multiplication by a fixed character
in the identity component thus preserves `HasSignValue`. On the simply
connected torus the restrictions of $t$ form a continuous family of fixed
characters through one. Connectedness puts each in the identity component.
`sc_values` multiplies by this restriction and by its inverse in opposite
directions to identify both value predicates for $\Delta_I$ and absolute
$\Delta_{III_1}$.

For two choices, write $l,r$ for the maps from their simply connected
tori to the invariant quotient $U$, and $\varphi$ for the lattice comparison
in `IsSUElement`. `quotient_multiplier` uses the
[integral projection](WeilLSProjection.md) from $Y(U)$ to the second
simply connected lattice. It takes $r_*\nu'$ to $\nu'$ and $l_*\nu$ to
$\varphi\nu$. Composing the second restricted character with this projection
gives the required right restriction. Agreement in pinned coordinates and
surjectivity of the pinned lattice map give the left restriction. The
projection kills every $m$ satisfying
$$n m=r_*\varphi\nu-l_*\nu,\qquad n\in\mathbb Z\setminus\{0\},$$
so the character is trivial on the saturated difference lattice.

The family on $U$ is coordinatewise continuous through one.
`quotient_fixed` deduces fixedness from the two restrictions, and `neutral`
places it in the identity component. `relative_values` now changes the
fixed dual witness by this character or its inverse. This proves equality
of the relative pairing predicates with the same cohomology class and
the same saturation condition.

## Transport of evaluations

`adjust` multiplies only $s_T$ by $t(z)$. In `choice` the unchanged
extension gives the same $\Delta_{III_2}$ predicate. The preceding
predicate equalities preserve the chosen values, hence both the quasi-split
part and $\Delta_0$. `inner` adjusts the two choices simultaneously,
retaining the twist cochain and the quotient. The relative predicate
equality preserves its chosen value as well, giving a witness for the
same inner-form relative value for $E$.
