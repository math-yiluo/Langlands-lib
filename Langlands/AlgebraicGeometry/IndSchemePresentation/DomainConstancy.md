# Constant families in an ind-scheme

Let $P$ be a presentation over a field $K$ of a functor $F$ on commutative
$K$-algebras. Write `fromGround A` for the structure map $K\to A$.
`ConstantOnDomains F` means that every family over an integral domain comes
from a $K$-point.

## Detection on extensions

`eq_fromGround_of_injective` says that an $A$-family which becomes a given
constant family over an injective extension $A\to B$ already equals that
constant family over $A$. Indeed, put the family and the given $K$-point in
a common stage $Y$. Stagewise injectivity gives equality of their pullbacks
as morphisms from $\operatorname{Spec} B$. The section
$\operatorname{Spec} K\to Y$ is a closed immersion. Its pullback to
$\operatorname{Spec} A$ is a closed immersion through which
$\operatorname{Spec} B\to\operatorname{Spec} A$ factors. The induced map
on global sections is injective since its composite is injective. Thus the
pullback is an isomorphism, as required. This argument works without any
separatedness or finite type assumption on $Y$.

By applying this result to the algebraic closure of the fraction field,
`constantOnDomains_of_fields` reduces constancy on domains to surjectivity
of $F(K)\to F(L)$ for every algebraically closed extension $L/K$.

## Dimension and points

`ConstantOnDomains.dim_le_zero` proves $\dim P\leq 0$. For a monic family
over an integral domain $A$, constancy makes any two maps $A\to B$ equal.
The unique family over $A$ in the point scheme is therefore monic too. The
dimension test in `Langlands.AlgebraicGeometry.IndSchemePresentation.Dimension`
bounds the dimension of $A$ by that of the point scheme.

If $K$ is algebraically closed and the stages are of finite type, each stage
is then locally Artinian and quasi-compact. Its underlying space is finite
and its rational points inject into that space. This gives
`ConstantOnDomains.finite_stagePoints`, the finiteness hypothesis in
`GeometricTopologyStatement`.

These are general criteria for the discrete quotient in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.8, pp. 48–49. Applying them to a
particular quotient requires checking the field extension condition.
