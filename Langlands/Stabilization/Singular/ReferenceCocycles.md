# Comparing the transporter cocycles

This is the cocycle calculation behind the application of Lemma 2.8 in
Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §6.8,
p. 384. It uses the transporter convention of §6.2 and the twisting
convention of §2.7, p. 377.

Let $p$ carry the old rational reference point to the new one and let
$\varphi:I\to I'$ be the induced geometric isomorphism of their centralizers
in the derived group, with the discrepancy in `ReferenceTwist`. Every
adelic point in the original geometric class lies in the new one. One can
choose a locally constant diagonal cocycle $b$ in the second centralizer
such that $\varphi$ identifies the Galois action on the first centralizer
with $\operatorname{Int}(b_\sigma)\sigma$ on the second over the geometric
adeles. There are locally constant representatives $z,z'$ of the two
transporter classes for which, at every $\sigma$, some lift $t_\sigma$
of $z_\sigma$ satisfies

$$
z'_\sigma=[\varphi(t_\sigma)b_\sigma].
$$

Brackets mean reduction modulo the diagonal centre. The underlying identity
comes from multiplying the old transporter on the left by the image of $p$
and using the same ambient discrepancy lifts at both reference points.
