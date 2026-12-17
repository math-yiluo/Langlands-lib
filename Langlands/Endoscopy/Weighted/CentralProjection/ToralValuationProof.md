# Strict positivity under isogenies and products

The theorem `toralValuation` in this module proves
[`ToralValuationStatement`](ToralValuation.md) at its universe levels
`u, v`. The statement has three clauses: natural numbers prime to the
residue characteristic $p$ are valuation units; a pullback of character
groups $f:X\to Y$ whose image has index prime to $p$ satisfies
`UnitCokernel p f`, and under `UnitCokernel p f` positivity of $y\circ f$ is
equivalent to positivity of $y$; for a pullback into a product $Z\times D$
the splitting `Splits f x z d` makes positivity of $x$ equivalent to
positivity of $z$ and of $d$. The proof treats them in this order. The
multiplicative valuation of the valued field $E$ is denoted by $v$; the
only Library input is the statement module itself, and the argument uses
Mathlib's valuation-ring API.

## Units prime to the residue characteristic

Let $\mathcal O$ be the valuation ring `(valuation E).integer` and let $n$ be
a natural number with $p\nmid n$. The residue field of $\mathcal O$ has
characteristic $p$ by hypothesis, so the residue of $n$ is nonzero
(`CharP.cast_eq_zero_iff`). An element of a local ring with nonzero residue
is a unit (`IsLocalRing.residue_ne_zero_iff_isUnit`), and a unit of the
valuation ring has valuation one
(`Valuation.Integers.isUnit_iff_valuation_eq_one`). Hence $v(n)=1$. This
fact is the hypothesis `hu` of the rest of the proof.

## Pullbacks with a prime-to-$p$ cokernel

The index of the image of $f$ annihilates its cokernel: for every
character $\chi$ of $Y$ the multiple $[Y:f(X)]\,\chi$ lies in $f(X)$
(`AddSubgroup.nsmul_index_mem`). Thus when $p$ does not divide the index,
the index itself is the integer required by `UnitCokernel`.

The private lemma `positive_iff` proves the equivalence of positivity under
`UnitCokernel p f`, given `hu`. Positivity of $y$ implies positivity of
$y\circ f$ by evaluating at $f(\chi)$. Conversely let $n$ be an annihilator
with $p\nmid n$ and let $\chi$ be a character of $Y$. Choose $\psi$ with
$f(\psi)=n\chi$. Since $y$ is additive,
$$
v(y(f(\psi)))=v(n)\,v(y(\chi))=v(y(\chi)),
$$
so $v(y(\chi))<1$ follows from $v(y(f(\psi)))<1$.

## Products

Given `Splits f x z d`, the evaluation $x$ equals the pullback along $f$ of
the coproduct map $(\chi,\psi)\mapsto z(\chi)+d(\psi)$ on $Z\times D$, so
`positive_iff` reduces the claim to positivity of that coproduct map.
Testing pairs with one coordinate zero gives positivity of $z$ and of $d$.
Conversely the ultrametric inequality bounds $v(z(\chi)+d(\psi))$ by the
maximum of two values strictly below one.
