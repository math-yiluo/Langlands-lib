# The deformed sum of twisted unit integrals: integral comparison and reduction

This module concerns the two halves of
[`UnitDeformationStatement`](UnitDeformation.md), from Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–196.

- `unitIntegralComparison : UnitIntegralComparisonStatement` has no
  hypotheses. It uses `ChamberWeight.signedLevi : SignedLeviStatement` from
  [LeviWeightProof](LeviWeightProof.md).
- `unitSum_of` derives `UnitSumStatement` from two statements taken as
  hypotheses: `OuterFiberStatement` from [OuterFiber](OuterFiber.md) and
  `AssemblyLimitStatement` from [OrbitAssembly](OrbitAssembly.md).
  The first one is used with the universes of `unitTerms`, so that the
  ambient group, the intermediate group and the inner group all live in
  the universe of the field.
- `unitDeformation_of` combines the two and derives
  `UnitDeformationStatement` from the same two hypotheses.

This file does not prove `OuterFiberStatement` or `AssemblyLimitStatement`.

## General position

`GenericEq S f g` asks that $f(a)=g(a)$ for $a$ near one with
$\mathrm{eval}\,\alpha\,a\ne1$ for all $\alpha\in S$, and `positions F S`
is the set of these $a$. An eventual equality along
$\mathcal N[\mathrm{positions}]\,1$ is thus a generic equality
(`eventually_nhdsWithin_iff`). Generic equality is transitive, and it is
compatible with sums and scalar multiples, since finitely many eventual
conditions can be imposed at once.

## The integral comparison

Let $D$ be a `UnitDeformation` for the orbit $P$, the unit $U$ and the
quotient measure $M.\nu$ on $Z\backslash G$. Take $h$ near one in general
position such that the following three conditions hold, each of which
holds eventually:

- each intermediate integrand is integrable (`D.IntegrableAt h`);
- $P.\delta(h)$ is the discriminant factor $s_h$ of $\sigma_h$
  (`D.scalar`);
- on the nonzero test locus the weight $P.v(h,x)$ is
  $\mathrm{twistedWeight}(a,\mathrm{modified}(H(x),\alpha,t_h))$ with
  $t_h=\mathrm{parameters}(\chi,c,h)$ (`D.weight`).

*Pointwise identity.* Let $I_L$ be the integrand of
$J_L(h)=$ `D.value L h` on $Z\backslash G$, that is the descent of
$$
x\longmapsto U.\mathrm{test}(x^{-1}\cdot P.p(h)\cdot x)\,\omega(x)\,
  \mathrm{twistedWeight}(L,T_L(x)),
$$
and let $k_L$ be `D.coefficient L`. At the coset $Zx$ the integrand of $P$
is $P.f(x^{-1}\cdot P.p(h)\cdot x)\,\omega(x)\,P.v(h,x)$, and
$P.f=U.\mathrm{test}$ (`D.test`). If the test vanishes at
$x^{-1}\cdot P.p(h)\cdot x$, the integrand of $P$ and every $I_L$ vanish
at $Zx$. Otherwise `D.weight` rewrites $P.v(h,x)$ as the modified weight.
`signedLevi`, applied to the heights $H(x)$ and to the intermediate heights
$T_L(x)$, whose hypotheses are the fields `positive`, `projects`, `mem` and
`allowed` of $D$, gives
$$
\mathrm{twistedWeight}(a,\mathrm{modified}(H(x),\alpha,t_h))
 =\sum_L k_L(h)\,\mathrm{twistedWeight}(L,T_L(x)).
$$
The coefficients of `signedLevi` are by definition the `coefficient L` of
$D$. Multiplying by the test and the character gives
$P.\mathrm{integrand}(h)=\sum_L k_L(h)\,I_L$ on all of $Z\backslash G$.

*Integration.* Since each $I_L$ is integrable, `integral_finsetSum` and
`integral_const_mul` give
$$
\int P.\mathrm{integrand}(h)\,dM.\nu=\sum_L k_L(h)\int I_L\,dM.\nu .
$$
Multiplying by $P.\delta(h)=s_h$ and comparing with
$J_L(h)=s_h\int I_L\,dM.\nu$ (`twistedUnitIntegral`) gives
$$
\sum_L k_L(h)\,J_L(h)=P.\mathrm{integral}(M.\nu,h).
$$
This holds for every such $h$, hence generically. No coefficient or test
value is inverted.

## The limit of the sum

Fix a finite type $\iota$ and coefficients $k_i$. Let $J$ lie in
`unitTerms S k`. Its data are a common orbit $P$ with a `UnitDeformation`
$D$, a bijection $i$ from the intermediate Levi spaces to $\iota$, outer
measures $N$ with `P.Outer S N`, eventual integrability of the
intermediate integrands, and generic equalities
$k_{i(L)}=$ `(D.coefficient L).value` and $J_{i(L)}=$ `D.value L`.
Reindexing by $i$ (`Equiv.sum_comp`) and imposing the finitely many
generic equalities at once gives
$$
\sum_{j\in\iota}k_j(h)J_j(h)=\sum_L (D.\mathrm{coefficient}\,L)(h)\,
  D.\mathrm{value}(L,h)
$$
generically. The right side is generically $P.\mathrm{integral}(M.\nu)$ by
`unitIntegralComparison`. The outer measures $N$ are formed with the
quotient measure $M$ of $Z\backslash G$, so `OuterFiberStatement` gives an element $g$ of the complex span of
`correctedTerms` with `GenericEq S (P.integral M.ν) g`. By transitivity
$f=\sum_j k_jJ_j$ is generically equal to $g$.

For fixed $k$ the map $J\mapsto\sum_j k_jJ_j$ is complex linear. The set of
families $J$ for which this sum is generically equal to an element of the
span of `correctedTerms` therefore contains $0$ and is closed under sums
and scalar multiples. Induction on the span (`Submodule.span_induction`)
extends the previous paragraph to every $J$ in the complex span of
`unitTerms S k`. Under `SeparatesConstants` in characteristic zero,
`AssemblyLimitStatement` applied to $f$ gives `CompactValue S f u` and the
convergence of $f$ along $\mathcal N[\mathrm{positions}]\,1$ to
$u=\mathrm{limUnder}$, which is `UnitSumStatement`.
