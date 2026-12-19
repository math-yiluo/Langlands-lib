# Restriction of the ambient character

The character $\omega$ in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.4 (5), multiplies the group transfer factor. Its Weil
parameter occurs in the endoscopic relation in *L’endoscopie tordue n’est
pas si tordue*, §1.3 (4)(a), with torus form on p. 32 following (6).
This module explains how that relation and two instances of naturality
identify the multiplier for right conjugation.

## Changing a geometric lift

`TorusAbelianization` uses a torus complex $C=[U\to V]$ for the ambient
cover $\pi:G_{\rm sc}\to G$. Write the embeddings of the tori implicitly.
A `Rep` of $a$ consists of a geometric lift $h$ and a cycle $(z,b)$ with
$a=\pi(h)b$ on geometric points and $z_\sigma=\sigma(h)^{-1}h$.
Given another such expression $a=\pi(k)b'$, the preimage property of $U$
places $u=k^{-1}h$ in $U$ since $\pi(u)=b'b^{-1}$. Then
$z'_\sigma=\sigma(u)z_\sigma u^{-1}$, which in the commutative torus is
$z_\sigma u^{-1}\sigma(u)$. Thus `change` gives precisely multiplication
by the total boundary of $u$.

`HasParameter` expresses the character formula with a specified pairing
and dual cycle, on some representative at each rational point. `eval`
applies boundary invariance to obtain the formula on every representative.
In particular `trivial_on_sc` uses the identity cycle and bilinearity to
prove triviality on the images of fixed simply connected points, assuming
regularity of the constant cocycle.

## Embedding the descended abelianization

`AbelianLift.Inclusion` records the maps on both covers and on both tori
of the descended and ambient groups. The image of the geometric lift
$t_a$ of `AbelianLift` and the pushforward of its cycle give an ambient
representative by compatibility with the two rational point maps and
Galois equivariance. `restrict` applies `eval` to this representative and
uses naturality to move the torus map to the dual variable.

For a dual cycle $(\alpha,1)$, the dual map $q$ gives $(q_0\circ\alpha,1)$.
`weight_eq_restrict` projects the torus endoscopic relation through $q_0$,
which kills $t_w\hat\theta(t_w)^{-1}$. It then uses
`AbelianLift.character_eq_weight` with the naturality for the map into
the twisted complex of Mœglin–Waldspurger I.6.3. This step requires the
projected endoscopic point to have the prescribed image in the dual
adjoint torus and the twisted pairing on the stabilizer to give the Lie
orbit character. Under these hypotheses the right conjugation weight is
$\omega\circ i$ for the inclusion $i$ of rational points.
