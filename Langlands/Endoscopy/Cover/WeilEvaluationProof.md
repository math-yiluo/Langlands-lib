# Evaluating parameters on the pseudo-universal torus cover: the proof

`weilEvaluation` proves `WeilEvaluationStatement` in the pullback model
of (2.2.1) of Kaletha, *Covers of reductive groups and functoriality*,
pp. 12–14 (`kaletha-covers-2209-14357-v2`). The product and quotient
formulas implement the character calculation in the proof of
Proposition 4.5.1, p. 67. Write a point of `UniversalTorusCover` as
$p=(s,\eta)$, with $s\in S$ and $\eta$ a character of the discrete group
`BoundedPairs`; for a bounded pair $b$ of label $t$ the value $\eta(b)$ is
the $\eta(t,b)$ of the statement's page.

## Independence of the decomposition

`value_unique`: suppose $(b,z)$ and $(b',z')$ both decompose the same
cochain with the same label $t$. Since `AnalyticDual.character ρ` is
injective, $bz=b'z'$ pointwise. The quotient $b/b'$ of the bounded pairs
lies in the kernel of the negative differential, and its underlying
ordinary cocycle (`kernelCocycle`) is $z'/z$. The defining relation of
the pullback at $p$ gives
$$
 \eta(b)/\eta(b')=L(z')(s)/L(z)(s),
$$
and cross multiplication gives $\eta(b)L(z)(s)=\eta(b')L(z')(s)$.

## Products and quotients

`values_product`: multiplying (or dividing) the bounded pairs and,
separately, the ordinary cocycles of two decompositions gives a
decomposition of the product (or quotient) of the labels and of the
cochains. Since $\eta$ and $z\mapsto L(z)(s)$ are homomorphisms, its value
is the product (or quotient) of the two values.

## Existence

`cochain_decomposition`: given a parameter cochain $c$ of label $t$ and a
bounded pair $b$ whose negative differential is $t$, the quotient of $c$
by the cochain of $b$ is an ordinary cocycle, because the two occurrences
of the inflated two-cocycle in the cochain equations of $c$ and of $b$
cancel.

`evalCharacter`: for a bounded pair $b$ and an ordinary cocycle $z$, the
map $p\mapsto\eta(b)L(z)(s)$ is a continuous character of the cover. Its
first factor is the continuous evaluation `dualEvaluation` at $b$ and its
second is $L(z)$ composed with the projection to $S$.

For the first clause of the statement, `BoundedCochainLifting` gives a
bounded pair $b$ of label $t$, and `cochain_decomposition` writes $c=bz$.
At each $p$ the value of `evalCharacter` at $(b,z)$ satisfies
`HasWeilValue`, and by `value_unique` it is the only such value; this is
the graph characterization. The image of a kernel element $\kappa$ has
first coordinate $1$, so the second factor is one, and the first factor
is $\kappa$ evaluated at the negative differential of $b$, that is
$\kappa(t)$.

For the second clause, an ordinary cocycle $z$ is decomposed with the
identity bounded pair, which gives the value $L(z)(s)$ at
$s=$ `U.rightHom p`. Uniqueness of values and their products and
quotients are `value_unique` and `values_product`.
