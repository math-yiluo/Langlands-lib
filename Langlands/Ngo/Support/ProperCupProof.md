# Pullback on shifted endomorphisms and cohomology with compact support

`Langlands.Ngo.Support.properCup` proves `ProperCupStatement`. Let $K$ be a
field of positive characteristic different from the prime $\ell$. Write
$\mathbf 1_X$ for the unit in the bounded constructible category on $X$.
The proof first treats separated schemes of finite type over $K$, then
compares the two pullbacks for proper maps between proper schemes.

## Pullback on the ring

For $h:Y\to X$, write $u_h:h^*\mathbf 1_X\simeq\mathbf 1_Y$ for the inverse
of the monoidal unit isomorphism and $c_{h,i}$ for the shift comparison of
$h^*$. Given $x:\mathbf 1_X\to\mathbf 1_X[i]$, its image under `cupMap` is
$$
  u_h[i]\circ c_{h,i}\circ h^*(x)\circ u_h^{-1}.
$$
`ShiftedEnd.map_incl` identifies the image of the homogeneous inclusion of
$x$ under `cupPullback` with the inclusion of this class. The identity and
composition isomorphisms for derived pullback commute with shifts and
respect the comparisons $u_h$. Thus `map_eq`, which applies
`ShiftedEnd.map_iso`, reduces the two ring map identities to
`ShiftedEnd.map_id` and `ShiftedEnd.map_comp`. In particular, for
$g:Z\to Y$ the pullback along $h\circ g$ acts first by pullback along $h$
and then by pullback along $g$.

## Moving the shift and applying proper adjunction

`cupShift_eq` identifies `cupShift` with the explicit map `down` given by
$$
 \mathbf 1_X[-i]\xrightarrow{x[-i]}\mathbf 1_X[i][-i]
   \xrightarrow{\sim}\mathbf 1_X.
$$
For the structure map $a_X:X\to\operatorname{Spec}K$, precompose this map
with $a_X^*(\mathbf 1[-i])\simeq\mathbf 1_X[-i]$ to obtain `pullClass`,
denoted by $p_X(x)$. Naturality of the cancellation of opposite shifts gives
`down_map`. Applying it with the shift comparison for a composite in
`down_comp` yields `pullClass_comp`. Under the identification
$a_Y^*\simeq h^*a_X^*$ this says
$$
  p_Y(\operatorname{cupMap}_i(h)(x))=u_h\circ h^*(p_X(x)).
$$

Now suppose $X$, $Y$ and $h$ are proper. Write $t_X(x)$ for `adjClass`, the
transpose of $p_X(x)$ under $a_X^*\dashv Ra_{X!}$, and let
$u_h^\sharp:\mathbf 1_X\to Rh_!\mathbf 1_Y$ be the transpose of $u_h$.
The lemma `transpose_comp` uses `compactPullback_comp_aux` to compare the
adjunction units after transporting the right adjoints along the proper
isomorphisms $Rf_!\simeq Rf_*$. Expanding each transpose by its adjunction
unit and using naturality gives the successive transposes. In `adjClass_comp`
this expresses the transpose for $a_X\circ h$ as the composite
$$
 \mathbf 1[-i]\xrightarrow{t_X(x)}Ra_{X!}\mathbf 1_X
 \xrightarrow{Ra_{X!}(u_h^\sharp)}Ra_{X!}Rh_!\mathbf 1_Y
 \xrightarrow{\sim}Ra_{Y!}\mathbf 1_Y.
$$
`adjClass_congr` transports along $a_X\circ h=a_Y$. By `compactUnitMap_eq`
the last two arrows together are `compactUnitMap`, giving `adjClass_naturality`.

Finally `compare` represents `properCupEquiv` by including $t_X(x)$ into
the ambient derived category and precomposing with the inverse shift
comparison for this inclusion. Since `compactMap` acts by postcomposition
with the image of `compactUnitMap`, associativity proves the desired
equality in every degree. This additive comparison uses no separable
closedness hypothesis on $K$.
