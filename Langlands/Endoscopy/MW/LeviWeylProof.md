# Finiteness and composition of Weyl transporters

`leviWeyl` proves [the rational Weyl statement](LeviWeyl.md) for the
transporter sets of Mœglin–Waldspurger I.3.1.

## Detecting the transporter

Write $c_g(x)=gx\theta(g)^{-1}$ in the rational chart and take a source
origin $z$. If $c_g(z)$ belongs to the target, use it as target origin.
The [chart theorem](ParabolicProof.md) allows this choice. On every test
the ratio identity is
$$
c_g(x)c_g(z)^{-1}=g(xz^{-1})g^{-1}.
$$
Thus the equivalence of membership conditions for $x$ and $c_g(x)$ says
exactly that ordinary conjugation carries the image of $M$ to that of
$M'$. For the forward direction take $x=yz$ with $y$ arbitrary. The
reverse direction applies the ordinary condition to $xz^{-1}$.

## Multiplication of cosets

The formula for $c_g$ gives $c_h c_g=c_{hg}$, including inversion by
$g^{-1}$. Every $m\in M(F)$ stabilizes the source, since $m$ normalizes
$M$ and $m z\theta(m)^{-1}z^{-1}$ belongs to $M(F)$ by the origin
condition. This yields invariance under right multiplication by $M(F)$.

If $g$ transports the source to the target, then
$gM(F)g^{-1}=M'(F)$. For $a\in hM'(F)$ and $b\in gM(F)$,
$$
  (hg)^{-1}ab=(g^{-1}(h^{-1}a)g)(g^{-1}b)\in M(F).
$$
Conversely $x\in hgM(F)$ factors as $h(h^{-1}x)$. This proves the
composition law. Taking inverses of elements gives
$(gM(F))^{-1}=g^{-1}M'(F)$, and composition now gives the identity and
inverse laws.

## Finiteness

For each representative $g$, conjugate the chosen source parabolic $P$.
Equality of the transported ordinary Levi images identifies $M'$ with
$M$ inside this new presentation and gives an actual Levi inclusion of
$M'$ in $gPg^{-1}$. If $g$ and $h$ give the same parabolic, $g^{-1}h$
normalizes both $P$ and $M$. By `ParabolicPair.joint_iff` it belongs to
$M(F)$, so the two cosets agree. An infinite set of cosets would therefore
give arbitrarily large finite families of distinct parabolics with this
fixed Levi inclusion into $G$. That contradicts the
[bound for parabolics with a fixed Levi](../../GroupScheme/Rational/LeviParabolicFiniteProof.md).
