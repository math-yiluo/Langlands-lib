# Determining the sign from real equivalence

`harrisKottwitzVirtualChangeSquares` proves `HarrisKottwitzVirtualChangeSquaresStatement`.
The commutant theorem transports the real equivalence to the equation
$1=a b c(z)z$ in the real tensor product of the generated field $M$,
where $c$ is its involution and $a$ is a real unit. The fixed element $b$
comes from the fixed field $H$.

For each real embedding $\sigma$ of $H$, extend it to a complex embedding
$\varphi$ of $M$. The field $M$ contains the totally complex centre, so
this extension is complex. The corresponding infinite place is ramified
over $H$. By `NumberField.InfinitePlace.exists_isConj_of_isRamified`, a
nonidentity automorphism of $M/H$ acts by complex conjugation through
$\varphi$. Uniqueness in the quadratic extension identifies it with $c$.

The algebra map $j$ induced by $\varphi$ on the real tensor product then
intertwines the extended involution with complex conjugation, by induction
on tensors. Applying $j$ gives $1=a\sigma(b)|j(z)|^2$, hence
$a\sigma(b)>0$. The sign of $a$ thus chooses between $b$ and $-b$ once for
all embeddings. Applying `Langlands.numberFieldSumSq` finishes the proof.
