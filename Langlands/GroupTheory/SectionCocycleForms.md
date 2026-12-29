# Dual cocycles in quotient coordinates

Let $q:W\to G$ have a normalized [section](ExtensionPushout.md) $s$.
Let $r:\ker q\to A$ be a homomorphism to an abelian $G$-module, compatible
with conjugation by $W$. Write $c(g,h)=r(s(g)s(h)s(gh)^{-1})$ and let
$P:W\to E_c$ be the pushout map. Assume $G$ finite and take integral
modules $D,B$ with $G$ acting on $D$. Put $U=A\otimes D$, with diagonal
action, and write $k_s(g,w)=s(g)w s(gq(w))^{-1}$ as in
[the transfer formula](SectionTransfer.md).

`factorSum` assigns to $\varphi:U\to B$ the following dual cocycle on $W$,
written on evaluation at $d\in D$.
$$
 Z_\varphi(w)(d)=\sum_{g\in G}\varphi(r(k_s(g,w))\otimes gd).
$$
By `factor_eq` and equivariance of $r$, the first tensor component here is
$g(a)c(g,q(w))$ where $P(w)=(a,q(w))$. Thus `factorSum_eq` follows from
[the formula for `formOfTensor`](CocycleSplittingCharacters.md). The norm
symbol identity gives `factorSum_mul`, and `factorSum_kernel` evaluates
$Z_\varphi(n)(d)$ as $\varphi(N(r(n)\otimes d))$ on $n\in\ker q$.

Assume $r$ surjective. Then $P$ is surjective by lifting the two coordinates
separately, and its kernel is the kernel of $r$ inside $\ker q$. A dual
cocycle $z$ on $W$ trivial there factors through $P$ by the cocycle law.
`exists_pushout_cocycle` constructs the descent using a right inverse of $P$.
If $D$ is free and the class of $c$ satisfies `Tate.IsTateClass`,
`existsUnique_section_form` applies [the norm pairing](CocycleSplittingPairing.md)
to this descent. Surjectivity of $P$ preserves uniqueness of the form.

Suppose also that $B$ is divisible over $\mathbb Z$.
`existsUnique_factorSum_character` gives a unique $\chi:U^G\to B$ such
that for **every** $\varphi:U\to B$ the following are equivalent.

* $\chi=\varphi|_{U^G}$.
* There exists $b:D\to B$ with
  $z(w)(d)-Z_\varphi(w)(d)=b(q(w)^{-1}d)-b(d)$ for all $w,d$.

Indeed take the restriction of the unique form above. The equivalence
follows from `restrictForm_eq_iff` and surjectivity of $P$. To check
uniqueness, extend any other such character to $U$ by `exists_restrictForm`
and apply both equivalences to this same extension. All maps of modules in
these formulas are linear over the lifted integers.
