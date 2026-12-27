# The smaller orthogonal sections of a factored Weil parameter

This is a consequence of the plane model of `BlockModel.parameter` and the
elliptic composition `TorusCocycle.composed`. It explains which special
orthogonal class occurs in the common Weil factorization of
`blockEmbedding_parameter`.

Take a finite set of planes $I$, a smaller shape $s$ of orthogonal degree
$2(m+1)$ and a bijection $e:I\simeq\operatorname{Index}(s)$. The discriminant
character satisfies $\chi(j)=(-1)^{m+1}$. Use `chamberOrder` followed by
$e^{-1}$ to place the hyperbolic pairs of the smaller group. For a family
of circle cocycles on $I$, `blockSection` bundles the parameter of this
orthogonal block with its projection identity.

`blockSection_eq_composed` assumes equality on the complex Weil subgroup
between each input cocycle and the corresponding corrected cocycle of a
smaller exponent. It gives equality of the two sections on the **full** real
Weil group. Indeed, `BlockModel.ext_element` reduces the proof to the
projection and the standard matrix. In `blockCoordinates`, compare the two
operators one pair at a time by `weilMatrix_action` and
`pairCoordinates_action`. The normalized two-dimensional action uses the
complex restriction and the same exchange of axes on the odd coset.

For an ambient exponent $\xi$ and an index map $p$ from $I$ to the ambient
planes, `restrictedSection` starts with the ambient corrected cocycles
restricted along $p$. By `corrected_ofWeights`, the preceding criterion
applies with smaller exponent $\xi\circ p\circ e^{-1}$. This comparison of
restrictions accounts for the different rho shifts in the two chambers.
`blockParameter_pos` and `blockParameter_neg` give the corresponding
projections of the fibre product when $p$ includes the positive or negative
sign block. The opposite block can have any `BlockModel`. For an empty
block `emptyBlock_parameter` gives the identity on the Weil group.

Suppose the ambient chamber is $C$, the smaller chamber is $B$, and
$C.\mathrm{weight}\circ p=B.\mathrm{weight}\circ e$. For an ambient move
$a$ in chamber order (`unpermuted a`), `restrictedMove` retains the signs
along $p\circ e^{-1}$, even if a weight vanishes. Its exponent is the
restricted exponent. Thus the identity transporter gives
`restrictedSection_oriented`. Under `Discrete D x k` for the smaller data,
`weights_match` proves `restrictedSection_matches`. By
`OrientedSpectrum.iff_parity`, another move is oriented exactly when it
has the same parity or the restricted section is stable under the outer
action. These statements assume the smaller chamber and, for matching,
its discrete data. They do not construct a smaller real group or establish
transfer factor normalization.
