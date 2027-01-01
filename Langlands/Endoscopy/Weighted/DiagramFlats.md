# The fixed Levi flats of a diagram

`InvariantCut.Diagram.push` is the map on real fixed Levi cocharacters
induced by the torus quotient. This module supplies the vanishing
criterion used by `DiagramCut` and `DiagramComparison`. It is a linear
algebra consequence of the root table, the norm on the full torus and
the specified compatibility of actions. The application is to the
central shifts in Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.1.7(1), pp. 10–11 and II.4.4–8,
pp. 303–309.

## Transporting the cut

Let $M$ be a source Levi cut, let $T^*$ be the pullback on absolute
characters, and suppose the source action contains the diagram twist.
`CompatibleAction` means that for every target operator $u$ there are
a source operator $g$ and an element $w$ of the Levi Weyl group with
$T^* u = w g T^*$ on characters. No homomorphic choice of lifts is
required. Any additive functional killing the roots of $M$ is fixed
by the generating reflections of this Weyl group. If the functional
is also fixed under the source action, its composite with $T^*$ is
therefore fixed under the target action.

`targetRoots` selects those rows of the ambient table whose source
root belongs to $M$, using `firstIndex` to label the target roots.
By `pull_root`, the composite functional takes a target root to the
value on its source root multiplied by the length of the sum and the
two root factors. All these integers are positive. Applied to an
integral functional defining $M$, this proves `targetCut`. Applied
to a real cocharacter in the fixed flat, it shows that precomposition
by the rationalization of $T^*$ lands in the desired target flat.
This defines the real linear map `push`.

## Injectivity and the rank condition

`push_apply` computes the pairing against a restricted target weight.
In particular, pairing against the reverse norm pullback of a source
weight multiplies the original pairing by the positive period. This
uses `pull_back` and `image_sum`. Integral weights span the rational
character space, so their evaluations separate real cocharacters.
This proves `push_injective`.

`Characters.finrank_inside` counts the dimension of a fixed flat using
any integral basis of the image lattice. Real combinations of the basis
are independent by `combine_injective`. In the other direction, pairing
with the basis embeds the flat into the real coordinate space. Equality
of all those coordinates implies equality on the image lattice by basis
extensionality and hence equality on all absolute characters.

Consequently, if the two bases have the same cardinality, the injective
map `push` is surjective. Now `push_apply` and nondegeneracy of the two
inner products give `vanishing`. A target weight restricts to zero on
the target flat exactly when its pullback restricts to zero on the source
flat. The equal rank and action hypotheses are inputs to this argument.
