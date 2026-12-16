# The sign coordinate in compact binary endoscopy

`Langlands.Endoscopy.Real.compactBinaryDual` proves
[`CompactBinaryDualStatement`](CompactBinaryDualStatement.md). The normalized
sign identifies the dual hypercohomology group with $\{1,-1\}$. For a stable
section, the spectral class $A_0$ identifies the outer fibre of its centralizer
with that hypercohomology group.

The convention for $A_0$ comes from Kaletha, *On the local Langlands conjectures
for disconnected groups*, §4.10, p. 28, just before (4.10.1)
(`kaletha-disconnected-2210-02519-v2`, SHA-256
`8222d475faaccf2df5f3b2e5ba29d35e575feb6558c5e5d5ca93b00719270986`).
The two bijections follow from the binary torus calculation below.

## Detecting the class of a cycle

Write a cycle as $(c,r)$ and its sign as $c(j)r$. The Weil action on
$D=\mathbb C^\times$ is trivial on the complex subgroup and inversion on
its other coset. Thus it fixes every $u$ in the kernel of squaring, since
$u^{-1}=u$. In particular $(1,u)$ is a cycle of sign $u$, proving surjectivity.

For injectivity, take a representative $(c,r)$ of a class in the kernel.
Then $c(j)=r^{-1}$. Choose $g\in D$ with $g^2=r$ by `CompactBinary.complex_square`.
By `cocycle_eq`, $c(w)$ is $1$ on the complex subgroup and $r^{-1}$ on the
other coset. These are precisely the values of $w(g)/g$, since
$g^{-1}/g=(g^2)^{-1}$. Hence $(c,r)$ is the boundary of $g$, and `classOf_eq`
identifies its class with the identity.

## Reaching a prescribed class from the outer fibre

Let $\chi(j)=-1$, let $e:D\simeq\widehat G$ be the multiplicative chart,
and put $a=\phi(j)_{\rm left}$. For a connected coordinate $s$ in `Outer`,
the inverse discrepancy in `spectralCycle` gives the formula `aZero_sign`

$$
\operatorname{sign}(A_0(s))=e^{-1}(a)^{-1}e^{-1}(s).
$$

Equality of classes gives equality of signs. Cancelling the common first
factor and applying injectivity of the inverse chart recovers $s$.

Stability supplies one intertwiner $s$. For each fixed sign $u$, `act_chart`
shows that every Weil element fixes $e(u)$. The dual group is commutative
by `CompactBinary.commute`, so multiplying the intertwining equation by
$e(u)$ proves that $s e(u)$ also intertwines. The displayed formula multiplies
its sign by $u$. Given a class $x$, take
$u=\operatorname{sign}(x)/\operatorname{sign}(A_0(s))$. Then $A_0(s e(u))$
has the sign of $x$, so injectivity of `sign` gives $A_0(s e(u))=x$.

## Conjugation to the canonical splitting

For any normalizing $h$, the left coordinate of
$h\phi(j)=(1\rtimes j)h$ gives $ha=h^{-1}$ because $j$ acts by inversion.
Thus $a^{-1}=h^2$. Applying $e$ to the sign formula and using inversion
for the outer automorphism $b$ gives

$$
e(\operatorname{sign}(A_0(s)))=a^{-1}s=h^2s=h s\, b(h^{-1}).
$$

This is the connected coordinate of the conjugate of $s\rtimes b$ by $h$.
