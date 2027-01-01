# Decomposing a Weyl element over the fibre

`chamberFibre` proves [ChamberFibreStatement](ChamberFibre.md) in the
coordinates of [ChamberParameters](ChamberParameters.md). Write $W$
for the ambient Weyl group and $W(\mu)$ for the Weyl group of the
connected centralizer.

## Transporters

Let $p=(\mu,\omega)$ and $q=(\nu,\eta)$ be normalized pairs.
By `Pair.classOf_eq_iff`, equality of classes is equivalent to
`Related p q`, condition (iii) of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, VII.1.1 (4), p. 750.
Take a witness $w$ to this relation. Write $v=bw$ for its unique
correction by $b\in W(\nu)$ carrying $\Sigma^+(\mu)$ to
$\Sigma^+(\nu)$. For each $\sigma$ write
$\eta_\sigma=a w\omega_\sigma\sigma(w)^{-1}$ with $a\in W(\nu)$.
Both $v\omega_\sigma$ and $\eta_\sigma\sigma(v)$ transport the positive
system at $\sigma\mu$ to the one at $\nu$. Their quotient is

$$
(v\omega_\sigma)(\eta_\sigma\sigma(v))^{-1} =
b a^{-1}\eta_\sigma\sigma(b^{-1})\eta_\sigma^{-1}\in W(\nu).
$$

Indeed, $\sigma(b^{-1})$ belongs to $W(\sigma\nu)$ and conjugation
by $\eta_\sigma$ sends it into $W(\nu)$ since $\eta_\sigma\sigma\nu=\nu$.
Uniqueness of chamber correction now gives
$v\omega_\sigma=\eta_\sigma\sigma(v)$. This proves (ii) in
`related_aligned`. Forgetting the positive systems gives (i), and
`Intertwines.related` recovers (iii) with identity corrections.
When $W(\mu)=W$, every aligned stabilizer element differs from the
identity by an element of $W(\mu)$. The same uniqueness argument
gives `fix_of_top`.

## Counting normalized pairs

For each $q$ in the normalized fibre over $X=p.\mathrm{classOf}$,
choose an aligned transporter $t(q)$ from $p$ to $q$.
The proof of `fibre_count` constructs a bijection onto $W$ given by

$$
(q,f,a)\longmapsto t(q) f a,\qquad
 f\in\operatorname{Fix}(p),\quad a\in W(\mu).
$$

For injectivity, the image determines the target parameter because
$a$ fixes $\mu$. Correcting the image at this parameter recovers
$t(q)f$ since the conjugate of $a$ by this transporter lies in the
target centralizer Weyl group. An aligned transporter determines both
the parameter and the cocycle of its target. This recovers $q$ and
cancellation gives $f$ and $a$.

For surjectivity correct $w$ to $v$ at $w\mu$. In `transport` the
pair $q$ has parameter $v\mu=w\mu$ and cocycle
$\sigma\mapsto v\omega_\sigma\sigma(v^{-1})$. The cocycle identity
follows by cancellation. Local constancy follows from that of
$\omega$ and the assumed local constancy of the Galois action on
each Weyl element, applied to $v^{-1}$. In `transport_mem`,
normalization follows by composing the transports $v$, $\omega_\sigma$
and $\sigma(v)^{-1}$. Then $t(q)^{-1}v$ belongs to the aligned
stabilizer. Conjugating $wv^{-1}\in W(w\mu)$ by $v^{-1}$ shows that
$v^{-1}w\in W(\mu)$. These factors give a preimage of $w$.

Finally `Aligned.target` shows that $t$ embeds the fibre in the
finite Weyl group. Taking cardinalities gives

$$
|\operatorname{Fib}(X)|\,|W(\mu)|\,|\operatorname{Fix}(p)|=|W|.
$$

This is the product form of VII.5.1 (4), p. 813, for $W=W^{G'}$,
and of the parallel formula on p. 814 for $W=W^\theta$.
