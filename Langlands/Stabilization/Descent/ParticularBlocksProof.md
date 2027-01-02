# Common finite blocks and the normalized Weil section

`ParticularDual.blocks` proves `BlocksStatement` from
[`ParticularBlocks`](ParticularBlocks.md). It uses the finite product
construction of [`MatrixTripletProof`](../../Endoscopy/MW/MatrixTripletProof.md)
and keeps the block indices explicit. This lets the second assertion apply
to **every** choice of blocks giving the two coordinates of a triplet.

## The finite action

Write $f=\mathtt{pinningStar}\ d$ and let $a$ be the inverse of
`pinnedTwist d θ`. By `starActionContinuity`, the subgroup fixing some
finite extension of the number field acts trivially under $f$. This
subgroup is open and its index equals the degree of the extension.
Thus $\ker f$ is open and has finite index, so the isomorphism of the
quotient with $\operatorname{im} f$ gives finiteness of the star image.

The finite geometric outer order hypothesis gives finite order of $a$
by `pinnedTwist.finiteOrder`. By `pinnedTwist.star`, every integral power
of $a$ commutes with every element of $\operatorname{im} f$. Hence
multiplication of the two inclusions defines a homomorphism $\varphi$
from the finite product
$$
Q=\langle a\rangle\times\operatorname{im} f.
$$
Take $p=(a,1)$ and $q(\tau)=(1,f(\tau))$. They commute in $Q$, their
images under $\varphi$ are $a$ and $f(\tau)$, and $q$ kills $\ker f$.
This gives `exists_blocks`.

## The chart for prescribed coordinates

Now let $B$ be any such `Blocks` and let $\pi$ be the Weil projection.
For $D=\mathtt{pinningDatum}\ d$, let $R$ be `bigRep D B.φ`, write
$r$ for its map on complex points, and put $S=\mathtt{blockShift}\ D$.
Use the matrices
$$
t=S(p),\qquad \sigma(w)=S(q(\pi(w))).
$$
By `B.kernel`, $\sigma$ is trivial on $\pi^{-1}(\ker f)$. This subgroup
is open, so `continuous_of_le_ker` gives continuity of $\sigma$.

`realize_blocks` uses `isClosedSubgroup_bigRep` and `rep_injective` for
the closed immersion and faithfulness. The membership test for $(g,w)$
is $g\sigma(w)^{-1}\in\operatorname{im}r$ by `mem_lgroupCarrier`.
The identity `blockShift_conj` applied to $q(\pi(w))$ and $p$ gives the
Weil and dual twist actions by `B.star` and `B.twist`. The latter uses
$a$ because dualization takes the inverse based action. The matrices
commute by `B.commute`, and the order of $p$ kills $t$.

Finally `selected X = B.coordinates` identifies the Galois L-group and
the twist matrix together. Pulling back the first equality along $\pi$
gives the block L-group for $q\circ\pi$ by definition. Once the matrix
sizes agree, the second equality identifies the twist. Thus
`chart_on_pullback` can use the two normalization proofs already in
`X.L`. The chart has this very twisted group, and the heterogeneous
equalities for $R$ and each $\sigma(w)$ follow by reflexivity in the
identified coordinates. The construction assumes a triplet with the
prescribed coordinates only in this second assertion.
