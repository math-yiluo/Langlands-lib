# The equivariant pushout of the torus L-group

`leviPushout` proves `LeviPushoutStatement`. The model is the crossed product
used in Kaletha, *On L-embeddings and double covers of tori over local fields*,
Definition 6.4.1(2) and the proof of Lemma 6.4.3, pp. 1283–84. Fact 6.4.4 on
p. 1284 gives a change of cocycle in the Weil form. The source is
`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.
The proof works for the supplied split extension and coefficient map, with
the action in the universal property prescribed by the ordinary splitting.

## The map into the twist

Write $u=\texttt{adjointCocycle}(f)(t)$, $c=\texttt{A.center}\circ
\texttt{analyticPull}(f)$ and $T(w,v)=t(q(w),q(v))$ in analytic coordinates.
Let $G=\texttt{CoveredLGroup}\ A\ u$ with kernel inclusion $i$, projection
$p$ and section $L$. By `CoveredLGroup.law` the extension is topologically
exact, $L$ is continuous and the twist has the specified transition maps.
Both pullbacks of characters are given by precomposition with $f$, so the
section product is

$$L(w)L(v)=i(c(T(w,v)))L(wv).$$

Normalization of the cocycle leaves products with kernel elements unchanged.
Thus $L(w)$ acts on $i(D)$ by the ordinary splitting. By `DualExtension.action`
and `analyticPull_smul` this gives
$L(w)i(c(z))=i(c(q(w)\cdot z))L(w)$.
Combining these identities gives

$$
 i(c(z))L(w)i(c(z'))L(v)
 = i\bigl(c(z\,(q(w)\cdot z')\,T(w,v))\bigr)L(wv).
$$

This is `CanonicalEmbedding.weilPoint_mul` in the image, so
`LeviPushout.torusMap` is the continuous homomorphism $J(z,w)=i(c(z))L(w)$.
Continuity follows from continuity of the two coordinates, $i$, $c$, $L$
and multiplication. Projection recovers $w$. Cancelling the common $L(w)$
then recovers $z$ because $i$ and `A.center` are embeddings and characters
which agree after precomposition with the surjection $f$ agree everywhere.
Since $c(z)$ is central in $D$, conjugation by $J(z,w)$ acts on $i(D)$ in
the same way as conjugation by $L(w)$.

## Extending a compatible pair

Write $H=\texttt{weilPullback}\ t\ q$ and $s(w)=(1,w)\in H$. The proof uses
only that $s$ is continuous and $pJs$ is the identity. Exactness gives a
unique $k(x)\in D$ satisfying

$$i(k(x))=x\,J(s(p(x)))^{-1}.$$

The right hand side is continuous in $x$, hence so is $k$ because $i$ is a
topological embedding. For the given maps $a$ and $b$, define
$F(x)=a(k(x))b(s(p(x)))$. This is continuous. To see that

$$F(i(d)J(y))=a(d)b(y),$$

put $w=p(J(y))$. Then $y\,s(w)^{-1}$ lies over the identity, so it has
coordinates $(z,1)$ for some $z$. Its images under $J$ and $b$ are
$i(c(z))$ and $a(c(z))$, respectively. Consequently $k(i(d)J(y))=d\,c(z)$,
and the factors $b(s(w))^{-1}$ and $b(s(w))$ cancel in $F$.

Every element has such a decomposition. In a product $i(d)J(y)i(d')J(y')$,
let $e$ be the conjugate of $d'$ under the ordinary splitting at $w$.
The relation for $J$ gives $i(de)J(yy')$ and the hypothesis on $b$ gives
$b(y)a(d')=a(e)b(y)$. The displayed formula therefore makes $F$
multiplicative. Taking $y=1$ or $d=1$ gives both restrictions, and any
homomorphism with these restrictions must obey the same formula on all of $G$.
