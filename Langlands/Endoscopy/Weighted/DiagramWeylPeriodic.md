# Periodic integral representatives of a Weyl action

This statement isolates a finite-level Frobenius equation from the proof of
§5.9(ii) of Waldspurger's *L’endoscopie tordue n’est pas si tordue*
(manuscript dated 15 May 2006, pp. 69–70), where the Frobenius action on a
reference torus is corrected by a Weyl element. Together with an integral
representative of the Weyl element and the Lang equation at finite unramified
levels, the statement gives [`DiagramWeylLangStatement`](DiagramWeylLang.md);
see [`DiagramWeylLangReduction`](DiagramWeylLangReduction.md).

## Setting

The setting is that of `DiagramWeylLangStatement`. $F$ is a nonarchimedean
local field of characteristic zero, and $\sigma$ is `diagramFrobenius F`, a
lift of arithmetic Frobenius to $F^{\mathrm{sep}}$. $H$ is connected reductive
over $F$ with a reductive integral model $M$. $T$ is a maximal $F$-torus of $H$
(`IsMaximalTorus t`) with an integral model $Q$ satisfying
`IsIntersectedModel t Q M`. $U$ is the image of $T(F^{\mathrm{sep}})$ in
$H(F^{\mathrm{sep}})$ under $t$. $K$ is `unramifiedUnit M`, the integral points
of $M$ over the ring of integers of the maximal unramified extension, viewed in
$H(F^{\mathrm{sep}})$.

## Statement

`DiagramWeylPeriodicStatement` asserts the following. Let $n\in K$ normalize
$U$, that is, $nUn^{-1}=U$. Then there is $c\in K$ that induces the same
conjugation as $n$ on $U$,
\[
  c\,a\,c^{-1}=n\,a\,n^{-1}\qquad(a\in U),
\]
and whose inverse has a periodic Frobenius defect
(`PeriodicDefect σ c⁻¹`): for some $k>0$,
\[
  \sigma^{k-1}(c^{-1})\cdots\sigma(c^{-1})\,c^{-1}=1,
\]
or equivalently $c\,\sigma(c)\cdots\sigma^{k-1}(c)=1$.

## Mathematical content

The element $n$ itself need not have a periodic defect. Since $n$ is defined
over a finite unramified level and the Weyl group is finite, some product
$P=n\,\sigma(n)\cdots\sigma^{d-1}(n)$ with $d>0$ centralizes $U$ and hence
lies in $U$. Write $L$ for the completion of the maximal unramified extension.
Lang's theorem for the reductive model $Q$ over the integers of $L$ gives an
integral point $v$ of $T$ over $L$ with $v^{-1}\sigma^d(v)=P^{-1}$. Since the
points of $T$ over $L$ commute, the element $m=v^{-1}n\,\sigma(v)$ satisfies
\[
  m\,\sigma(m)\cdots\sigma^{d-1}(m)=v^{-1}P\,\sigma^d(v)=1 .
\]
Hence $\sigma^d(m)=m$, so $m$ comes from an integral point $c$ over a finite
unramified level. Conjugation by $\sigma(v)$ and by $v$ is trivial on the image
of $U$, so $c$ and $n$ induce the same conjugation on $U$.

Conversely, the statement follows from `DiagramWeylLangStatement`. Take
$g\in K$ with $\operatorname{Int}(g\sigma(g)^{-1})=\operatorname{Int}(n)$ on
$U$, and put $c=g\sigma(g)^{-1}$. Then $c^{-1}=\sigma(b)^{-1}b$ with
$b=g^{-1}\in K$. If $\sigma^k(b)=b$ with $k>0$, the defect product of length
$k$ is $\sigma^k(b)^{-1}b=1$, so $c^{-1}$ has a periodic defect. The statement
is thus no stronger than the target it serves.
