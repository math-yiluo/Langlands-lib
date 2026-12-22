# The weight formula for a realized pinned expansion

`pinnedWeight` proves `PinnedWeightStatement` (module
`Langlands.Endoscopy.Weighted.FacetInitial`). The statement is about a realized
expansion `e : C.Expansion w` of pinned data `C` with transport `t`. Then
`C.WeightFormula t` holds. Take `σ` realizing a tame operator `τ`, and write the
normalizer correction as

$$E^{-1}(g^{-1}\,\sigma(g)) = (z \gg \iota)\cdot \prod_{b \in L} \mathrm{simpleLift}(b)$$

with any torus factor `z` and any list `L` of simple roots. Here `E` is
`Lie.affineBaseChangeEquiv` and `ι` is the torus inclusion of the split pinning.
Then every character `χ` satisfies

$$\mathrm{weight}(t.\mathrm{weight}\ \tau\ \chi) = \mathrm{simpleWord}(L) \cdot
  (\mathrm{galoisAction}\ \sigma).\mathrm{weightEquiv}(\mathrm{weight}\ \chi).$$

The proof uses no hypothesis on the residue characteristic or the rank, and it
does not use Galois preservation of the pinning. Of the realization, only its
`torus` field is used.

## One simple lift

Let `r : KostantRootMaps p c` be root maps for a split pinning `p` of a group
`G` over a field, and let `a` be a simple root. On a test scheme `Z` write
$A(x)$ for `rootPoint (r.pos a) Z x`, $B(y)$ for `rootPoint (r.neg a) Z y` and
$D(v)$ for `cocharacterPointAt Z p.inclusion (coroot a) v`.

* `rootPoint_gauss` restates `KostantRootMaps.relation` on scalar points. If
  $v = 1 + xy$ is a unit, then $A(x)B(y) = B(v^{-1}y)\,D(v)\,A(v^{-1}x)$.
* `rankOne_scaled_word` is the group-theoretic core. Suppose $A$ and $B$ are
  additive, satisfy this relation, and satisfy
  $D(v)A(v^{-1})D(v)^{-1} = A(v)$. Then
  $A(v)B(-v^{-1})A(v) = D(v)\cdot A(1)B(-1)A(1)$. Apply the relation at
  $x = v-1$, $y = 1$:
  $$A(v-1)B(1) = B(v^{-1})D(v)A(1-v^{-1}).$$
  Hence
  $$A(v)B(-v^{-1})A(v)\,(A(1)B(-1)A(1))^{-1} = A(v)B(-v^{-1})A(v-1)B(1)A(-1)
    = A(v)D(v)A(-v^{-1}) = D(v)A(v^{-1})A(-v^{-1}) = D(v).$$
* `rootWord_conjugates` lets $n = A(1)B(-1)A(1)$ and takes a torus point
  $h \in T(Z)$ with $v = a(h)$. The equivariance fields `pos_weight` and
  `neg_weight` give $h n h^{-1} = A(v)B(-v^{-1})A(v)$. The scaling hypothesis is
  `pos_weight` at the coroot point $D(v)$, whose root value is
  $v^{\langle a, a^\vee\rangle} = v^2$ (`KostantTransition.pairing_two`).
  Thus $h n h^{-1} = D(v)n$, that is, $n h n^{-1} = D(a(h))^{-1}h$. This is the
  image of $h$ under the torus endomorphism $\mathbb 1 - a \gg a^\vee$; the
  computation of this image follows the one in `KostantCorrectionRankOne`.
* `simpleLift_conjugates` specializes to $Z = \operatorname{Spec} k$, where
  `KostantRootMaps.simpleLift a` is $A(1)B(-1)A(1)$. Its conjugation then sends
  $h \gg \iota$ to $(h \gg (\mathbb 1 - a \gg a^\vee)) \gg \iota$.

The module `KostantCorrectionRankOne` computes the torus action of the other
representative $B(-1)A(1)B(-1)$ (`weylPoint`). It identifies that
representative with `simpleLift` in `simple_eq` only under
`GoodCharacteristic`, which supplies the unit $2$. The computation above works
with `simpleLift` directly, so it needs no condition on $2$.

## Words of simple lifts

`ofIdx_inv` records that a simple reflection in the Weyl group is its own
inverse (`RootPairing.Equiv.reflection_inv`). `simpleWord_conjugates` goes by
induction on `L`, with $P = \prod_{b\in L}\mathrm{simpleLift}(b)$ and a torus
point $h$. It gives a torus point $h'$ with $P(h \gg \iota)P^{-1} = h' \gg \iota$
and, for every character $\psi$,
$\psi(h') = ((\mathrm{simpleWord}\,L)^{-1} \cdot \psi)(h)$. The inductive step
conjugates first by the tail and then by the head simple lift $b$. The torus
endomorphism of `simpleLift_conjugates` acts on characters by the simple
reflection, by `Lie.characterValue_comp` and
`KostantTransition.reflected_character`. The word satisfies
$\mathrm{simpleWord}(b :: L) = s_b\cdot\mathrm{simpleWord}(L)$, and
$s_b^{-1} = s_b$.

## Galois descent of torus points

* `PinnedData.includePoint_inverseConjugate` shows that for $\sigma$ in
  $\mathrm{Gal}(K/F)$, $\sigma$ applied to $E(h \gg \iota)$ is
  $E(\mathrm{inverseConjugate}\ \sigma^{-1}\ h \gg \iota)$. The argument is that
  of `DiagramPinned.includePoint_inverseConjugate`. It combines
  `Lie.affineBaseChangeEquiv_target`, `affineBaseChangeEquiv_inverseConjugate`
  and `GroupScheme.affinePointsTarget_naturality`.
* `Expansion.point_injective` shows that the embedded torus
  $h \mapsto g\,E(h \gg \iota)\,g^{-1}$ of the chart is injective. The torus
  inclusion is a monomorphism by `isMaximalTorus`, and `E` is bijective.

## The weight formula

`Expansion.weightFormula` first rewrites the factorization hypothesis as
$\sigma(g) = g\,E((z \gg \iota) P)$. Fix a torus point $h$ and put
$h'' = \mathrm{inverseConjugate}\ \sigma^{-1}\ h$. Then
`simpleWord_conjugates` gives $h_3$ with $P(h''\gg\iota)P^{-1} = h_3 \gg \iota$.
Torus points commute, so conjugating further by $z \gg \iota$ changes nothing.
The Galois action is multiplicative, so $\sigma(\mathrm{point}\ h) = \mathrm{point}\ h_3$.

The `torus` field of `Chart.Realizes` gives $h'$ with
$\sigma(\mathrm{point}\ h) = \mathrm{point}\ h'$ and
$\sigma(\chi'(h)) = (t\chi)'(h')$, where $'$ denotes `C.L.weight`. Injectivity
gives $h' = h_3$. By `characterValue_inverseConjugate`,

$$\sigma(\chi'(h)) = (t\chi)'(h_3) = (W^{-1}(t\chi)')(h'')
  = \sigma\big(\rho(\sigma^{-1})(W^{-1}(t\chi)')(h)\big),$$

with $W = \mathrm{simpleWord}\,L$ and $\rho$ the Galois representation
`characterLattice.galoisRepresentation` on the characters of the torus.
Cancel $\sigma$. The two characters $\chi'$ and $\rho(\sigma^{-1})(W^{-1}(t\chi)')$
then agree at every $K$-point, so `Chart.character_ext` shows they are equal.
It applies because the torus is split over $K$, and $K$ is infinite since $F$
is (`LocalField.infinite_of_isNonarchimedeanLocalField`). Applying
$\rho(\sigma)$ and then $W$, and using `LeviHeightProof.galoisAction_weightEquiv`
to identify $(\mathrm{galoisAction}\ \sigma).\mathrm{weightEquiv}$ with
$\rho(\sigma)$, gives $(t\chi)' = W\cdot(\mathrm{galoisAction}\ \sigma).\mathrm{weightEquiv}(\chi')$.

`pinnedWeight` unfolds `PinnedWeightStatement` and applies
`Expansion.weightFormula`.
