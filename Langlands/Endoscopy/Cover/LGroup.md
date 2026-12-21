# L-group of a torus cover and the cochain description of parameters

The source is T. Kaletha, *Covers of reductive groups and functoriality*,
arXiv 2209.14357v2, §2.2, equation (2.2.2) and Corollary 2.2.4(3)–(4),
p. 14, with (2.2.1) and Proposition 2.2.2(2) on p. 13 for the sign
(`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).

## Construction and conventions

For an actual torus $T/F$ and a separable closure $K$, use the integral
module $M=X_*(T_K)$ and the Galois action $\rho$ of
`LocalDuality.torusAction F K T`. The definitions also work for an
arbitrary integral module with a group action. `AnalyticDual ρ` is
$\operatorname{Hom}(M,\mathbb C^\times)$ with `Endoscopy.evaluationTopology`.
It carries the contragredient action $s(a)(m)=a(\rho(s^{-1})m)$, in
agreement with `Data.SL2EllipticTorus.latticeDualAction` for the identity
map of the acting group. This topology on the complex dual is used for
parameters. The Galois two-cocycle $t$ still belongs to the discrete group
`TwoCocycle ρ` of normalized locally constant cocycles.

`lCocycle t` evaluates $t$ in this analytic dual. `TorusLGroup t` uses
`Langlands.NormalizedTwoCocycle.Extension` from `Langlands.GroupTheory.CocycleExtension`
with the product topology and the law
$$
(a,s)(b,r)=(a\,s(b)\,t(s,r),sr).
$$
Thus the underlying pair with first coordinate $1$ defines a continuous
section of sets, with multiplicative defect $t$. No splitting is imposed.
The torus itself remains the dual kernel, with its original Galois action.

## Statement

`TorusLGroupStatement` specializes `LGroupAt` to the actual torus and
every $t$. It asserts continuity of the group operations and short exactness
as topological groups, including a closed embedding of the kernel and an
open quotient map to $\Gamma=\operatorname{Gal}(K/F)$.

For any topological group $W$ with a continuous homomorphism
$q:W\to\Gamma$, `ParameterLift t q` consists of continuous homomorphisms
lifting $q$. Taking the Weil group and its natural map gives the parameter
problem of the corollary. `ParameterCochain t q` requires continuity and
$$
c(wv)=c(w)\,q(w)(c(v))\,t(q(w),q(v)),
$$
so the negative differential of $c$ in additive notation, or the inverse
of its differential in multiplicative notation, is the inflation of $t$.
`LGroupAt` requires an equivalence whose first coordinate is $c$. It must
identify `DiffersByBoundary`, multiplication by $w\mapsto a\,q(w)(a^{-1})$,
with `DualConjugate`, conjugation by $(a,1)$. It must also descend to an
equivalence of `CochainClasses` and `ParameterClasses` with the specified
effect on representatives. The assertion isolates the parameter side of
Corollary 2.2.4. The identification with genuine characters of the cover
requires the additional character correspondence of Proposition 2.2.2.
