# Localization of matrix endoscopic data

Kottwitz and Shelstad, *Foundations of twisted endoscopy*, Astérisque 255
(1999), §2.1, p. 17, take the global twisting class in
$H^1(W_F,Z(\widehat G))$ modulo the everywhere locally trivial classes.
In (2.1.4a) the actual cocycle $c$ appearing in the conjugation identity
must therefore represent the prescribed class $a$ at every place. A single
global coboundary relating them would impose a stronger condition.

## The global datum

`GlobalEndoscopicDatum L a f` uses the matrix model of
`Langlands.Endoscopy.Data.Basic`. Here $f_i:W_i\to W$ is a supplied family
of continuous homomorphisms. In the global application the index runs over
all places and these are local Weil maps. The construction is relative to
that family. It neither constructs the maps nor tests that the family
contains all places.

The datum stores a continuous central cocycle $a$, a function $c$, and an
`EndoscopicDatum L c` whose conjugation cocycle equals $c$. Thus the latter
is itself a continuous central cocycle. The cohomology condition internal to
`EndoscopicDatum L c` compares $c$ with itself. The substantive condition
`locallyCohomologous` compares $a\circ f_i$ and $c\circ f_i$. For each $i$
there is a $z_i\in Z(\widehat G)$ such that for all $(g,w)$ in the local
matrix L-group,

$$
 c(f_i(w)) = a(f_i(w))\,z_i\,g z_i^{-1} g^{-1}.
$$

In `GlobalStandardEndoscopicDatum` the twisting matrix and $a$ are trivial.
The actual cocycle is then everywhere locally trivial. The construction
concerns the dual side, with the same semisimplicity and splitting conditions
as in `Data.Basic`.

## Restriction and its properties

`MatrixLGroup.weilPullback` and `TwistedMatrixLGroup.weilPullback` take the
inverse image under $(g,w)\mapsto(g,f_i(w))$, keeping the twisting matrix.
The fiber at $1$ is unchanged because $f_i(1)=1$. This proves preservation
of the dual group and its center. The cocycle and coboundary equations pull
back by substitution.

`EndoscopicDatum.pullbackWith` takes the same inverse image of the endoscopic
subgroup and permits any prescribed local representative cohomologous to
the restriction of its conjugation cocycle. Closedness follows by continuity
on the ambient subgroups. A splitting $w\mapsto(r(w),w)$ pulls back to
$w\mapsto(r(f_i(w)),w)$. The connected centralizer condition is unchanged,
and the matrix coordinate of the conjugation equation restricts directly.
`EndoscopicDatum.weilPullback` specializes this construction to the pullback
of the original representative.

`GlobalEndoscopicDatum.localize` uses the witness at $i$ to return a local
datum for $a\circ f_i$. The lemmas `localize_s`, `localize_cocycle` and
`localize_dual` identify its semisimple element, conjugation cocycle and
endoscopic dual group. `localize_ofDatum` shows that starting with a global
coboundary witness gives the same result as ordinary restriction.
`GlobalStandardEndoscopicDatum.localizeStandard` returns a
`StandardEndoscopicDatum` for the pulled-back matrix L-group.
