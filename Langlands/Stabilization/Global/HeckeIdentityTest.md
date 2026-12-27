# A Hecke test normalized at the identity

`HeckeIdentityTestStatement` constructs the nonzero test needed in
[Hecke assembly](HeckeAssembly.md) for a source with identity local
symmetries. It is an auxiliary result for Arthur, *The Endoscopic
Classification of Representations*, §3.1, pp. 125–126 and 129, the
Hecke space in the component chart of (3.1.3), and §3.4, pp. 150–151,
(3.4.11). The same assembly is used for compatible families in Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, arXiv:1206.0882v5, §4.3, p. 95.

Let $G$ be connected reductive over a number field. Use the data of
[the adelic Hecke space](Hecke.md) with trivial central subgroup and
assume that the twist respects the joint infinite and finite factors
(`SeparatedInfinity`). For every open subgroup $U\le K_f$ there exists
a compactly supported test $f$ with $f(1)=1$ and
$$
 f(k^{-1}x)=f(x)=f(x\theta(k))\quad(k\in K_\infty),\qquad
 f(a,b)=f(a,1)\,\mathbf 1_U(b).
$$
The one in $f(1)$ is the identity in the left chart, corresponding to
$\theta$ in the component. The finite indicator is unscaled. Membership
in the Hecke space uses a common open level for both finite actions,
which may be smaller than $U$ if the twist does not preserve $U$.
