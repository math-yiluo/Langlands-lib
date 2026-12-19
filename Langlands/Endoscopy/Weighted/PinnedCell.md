# The pinned unipotent orbit over a splitting field

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, arXiv:2611.26750v1, Remark 2.3 and §2.11,
uses a Kostant section in the range where the Weyl order is invertible.
The following is an auxiliary formulation on regular semisimple elements.
It separates a unipotent orbit used for normalization from the choice of
a transverse slice.

For a split pinned group over a field $k$, take rank-one root maps as in
`KostantRootMaps`. The positive simple tangent multiplied by $c_a$ is the
pinned tangent and the opposite map is linked by the rank-one relation.
Write $f$ for `KostantRootMaps.lowering`, the sum of the negative simple
tangents, and $U^+,U^-$ for the two unipotent groups of points defined in
`KostantBigCell`. For a Cartan vector $H$, `InPinnedCell p f H Y` means
\[
  Y \in \operatorname{Ad}(U^+)(H+f).
\]

`PinnedCellStatement` assumes that $|W|$ is invertible in $k$. For every
integer scaling $c$ with each $c_a$ invertible in $k$, it asserts existence
of rank-one maps as above. For every such system and every `RegularCartan`
point $z$ with vector $H$ it asserts both of the following.

* Some $v\in U^-$ carries $H$ to $H+f$ by the adjoint action.
* For every regular $z'$ with $x_{z'}=x_z\circ w$ on the Cartan coordinate
  algebra for some $w\in W$, a unique $u\in U^+$ carries $H+f$ to $H'+f$,
  where $H'$ is the vector of $z'$.

This file states that result. It proves the following consequences.
`InPinnedCell.iff_of_transition` identifies orbits by composing with the
transition and its inverse. `PinnedCellStatement.translate` applies this to a
Weyl transition. `unique_between` gives simple transitivity on the whole
orbit. If $u,v$ carry $H+f$ to $Y,Y'$ respectively, $vu^{-1}$ carries $Y$
to $Y'$, and for any other such $g$, $v^{-1}gu$ fixes $H+f$. Uniqueness
for the identity Weyl element forces this product to be one.
`transport` composes the two unipotent steps to give a normalized lift
of $Y$ from $H$ and checks the inverse action.

Under `GoodCharacteristic`, `IsKostantValue.inPinnedCell` uses
`KostantPinningStatement` for the principal expansion to identify $f$ with
`principalMinus`. `KostantBigCellStatement` then gives membership for a
point of the principal slice with the same characteristic. The orbit
formulation alone asserts neither the existence of a section nor rational
descent of a representative.
