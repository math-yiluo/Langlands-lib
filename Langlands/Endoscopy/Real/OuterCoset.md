# Two extension fibres and the weighted operator

Let \(q:C\to A\) be a group homomorphism, \(K=\ker q\), and let
\(\eta:K\to\mathbb C^\times\) be a character. Fix an action
\(\alpha:A\to\operatorname{Aut}(G)\) and a complex representation
\(\pi\) of \(G\) on \(V\). There are no restrictions on dimension or
on the relative universes of \(C,A,G,V\).

* `ComponentExtension q η` consists of actual characters \(\rho\) of
  \(C\) with \(\rho|_K=\eta\).
* `SemidirectExtension α π` consists of representations \(P\) of
  \(G\rtimes_\alpha A\) on the same \(V\), satisfying \(P(g,1)=\pi(g)\).
  Multiplication is \((g,a)(h,b)=(g\alpha(a)(h),ab)\).

For \(\chi:A\to\mathbb C^\times\) the two `twist` operations give
\[
  \rho^\chi(c)=\chi(q(c))\rho(c),\qquad
  P^\chi(g,a)=\chi(a)P(g,a).
\]
Both factors restrict to one on the respective subgroups. The second
construction uses `Langlands.twist` along `SemidirectProduct.rightHom`.
The identity character acts trivially and successive twists multiply the
characters by pointwise multiplication. `IsEquivariantMatching M` means
\(M(\rho^\chi)=M(\rho)^\chi\) for a map from the first fibre to the second.
In particular one may take the inverse of an equivariant bijection going
from representation extensions to characters. A map suffices to compare
choices in its image.

For \(s\in C\), put \(a=q(s^{-1})\). `weightedCosetOperator ρ P s g` is
\[
  \rho(s)P(g,a)\in\operatorname{End}_{\mathbb C}(V).
\]
Here \(\rho(s)=\rho^\vee(s^{-1})\). `SameCosetEvaluations ρ σ P Q s`
requires equality of this operator for \((\rho,P)\) and \((\sigma,Q)\)
at each \(g\), and equality of the corresponding scalars
\[
  \rho(s)L(P(g,a)),\qquad
  \rho(s)L\left(\sum_{g\in t} b(g)P(g,a)\right)
\]
with their counterparts for \((\sigma,Q)\). The same complex linear
functional \(L\) on all endomorphisms is used on both sides. The finite
subset \(t\subset G\), coefficients \(b:G\to\mathbb C\) and \(L\) are
arbitrary. There is no claim of a trace on all endomorphisms in infinite
dimension.

## Origin and scope

These are algebraic definitions for the extension argument of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, Appendix E.1, pp. 195–197,
especially (1), (5), (6) and the paragraph after (ECR)
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
For the stable parameter class there, \(C\) models \(\pi_0(S_\varphi^+)\),
\(K\) models \(\pi_0(S_\varphi)\), and the outer component of the group
of real points is parametrized by \(g\mapsto g\theta\). For the outer
term one takes \(q(s)\ne 1\) with \(|A|=2\), so \(a=\theta\).

Kaletha–Mezo, §5.2, (5.2.5), pp. 33–36, treats fibres defined by
**containment** upon restriction. Page 36 includes a sign correction to
the correspondence. The convention for the dual and the component \(a\)
comes from §6.1, (6.1.1), p. 38 (`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`).
The fixed-model extension comparison here abstracts the special use in E.1.
Passing from those packet fibres to extensions, realizing the correspondence
on fixed models and verifying equivariance there are separate inputs.
