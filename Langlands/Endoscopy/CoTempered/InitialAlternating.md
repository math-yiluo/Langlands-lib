# Alternating identity over a discrete member

Let $I$ denote induction at exponent zero by a class $b$, $F$ the
corresponding Jacquet operator and $a$ the permutation of irreducibles
induced by positive Aubert duality. Assume the [packet and derivative
properties at zero](InitialSupported.md), commutation of $a$ with $I$
on formal sums, and that $a$ fixes each discrete member in the sense of
`InitialDiscrete`.

`InitialMovement` asks that, whenever $t$ is such a discrete member,
$b$ is absent from its parameter and $I[t]$ is nonzero, at least one
constituent of $I[t]$ is moved by $a$. It specifies neither a particular
constituent nor its image. In the connected case the
[exchange on rational points](InitialRationalExchange.md) provides this
movement once $I[t]$ is identified with a maximal cuspidal induction
with two distinct labels.

`InitialAlternatingStatement` deduces [`InitialRankOneOnSupport`](InitialExchangeOnSupport.md)
under these assumptions. In particular, for a tempered member $\sigma$
occurring in the indicated $I[t]$ one has

$$
[\sigma]+[a(\sigma)] = IF[\sigma].
$$

Both splitting and the displayed equality concern inductions with a
specified occurring member, as in [the unitary criteria](InitialUnitaryOnSupport.md). This is a derived step for the isolated
length-one class in Atobe–Mínguez, *The explicit Zelevinsky–Aubert
duality*, proof of Proposition 5.4, p. 398, used in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Lemma 7.2.2(2), p. 123.
