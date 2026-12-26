# Proof of the change of extremal weight in the order of a single wall

`gradedOrder` proves [`GradedOrderStatement`](GradedOrder.md). It applies
`gradedOrder_of_gradedLaw_filteredPole`, which derives the statement from
[`GradedLawStatement`](GradedLaw.md) and
[`FilteredPoleStatement`](FilteredPole.md), to their proofs `gradedLaw` and
`filteredPole`. The valuation argument follows the sketch on the page of the
statement, after Arthur, *The local behaviour of weighted orbital
integrals*, §3, p. 238, (3.4)–(3.5). The proof compares logarithms of norms
at two parameters $s$ and $ϖs$ instead of quotients of norms.

Throughout, $F$ is a nonarchimedean local field with the norm
`LocalGalois.localNormedField F`. This norm is ultrametric
(`LocalGalois.localNormedField_ultrametric`). Vectors carry the maximum norm.
Write $Δ_s$ for the displacement `D.Δ s` of a graded law $D$ and
$B_s=1-A(s)$ for its linear part.

## The pole order exists

`GradedLawStatement` gives a parameter $t_0$ with $\det B_{t_0}\ne0$ and one
filtration $W_0=F^n\supseteq\dots\supseteq W_m=0$. Every $B_s$ preserves
it, and $Δ_s(x+w)-Δ_s(x)-B_s w\in W_{i+1}$ for $w\in W_i$. Since `D.Δ` is
`displacement D.p D.A`, these are the hypotheses of `FilteredPoleStatement`
with $d=m$. It gives some $k$ with `Pole D.Δ v k`. So the set of pole orders
is nonempty and its infimum `D.poleOrder f` is a pole order (`Nat.sInf_mem`).

## Surjectivity at small nonzero parameters

- `det_one_sub_eval`: $\det(1-A(s))$ is the value at $s$ of the polynomial
  $\det(1-A)\in F[X]$ (`RingHom.map_det` for `Polynomial.evalRingHom s`).
  The value at $t_0$ is nonzero, so this polynomial is nonzero.
- `exists_eval_ne_zero_of_small`: a nonzero polynomial over a nontrivially
  normed field has finitely many roots. The set of its nonzero roots is closed
  and avoids $0$, so some ball $\|s\|<ε$ contains no nonzero root.
- `surjective_of_filtration`: let $B$ be an invertible matrix preserving
  every $W_i$, and let $Φ$ satisfy $Φ(x+w)-Φ(x)-Bw\in W_{i+1}$ for
  $w\in W_i$. The restriction of $B$ to $W_i$ is injective, hence
  surjective, so $B^{-1}$ preserves $W_i$. Then $Ψ=B^{-1}\circ Φ$
  satisfies $Ψ(x+w)-Ψ(x)-w\in W_{i+1}$. It is surjective by
  `UnipotentBijection.surjective_of_triangular`, and so is $Φ=B\circ Ψ$.

Hence $Δ_s$ is surjective for $0<\|s\|<ε$.

## Norms on a fibre

`eventually_norm_eq` works over any ultrametric nontrivially normed field $K$.
Let $g$ be a finite vector function with `Pole Δ g l`, given by a unit $u$
with $u(0)\ne0$ and numerators $Q_j$. Let $z$ be a point where the vector
$c=(Q_j(0,z))_j$ of constant coefficients is nonzero. Put
$q(s)=(Q_j(s,z))_j$, a vector of polynomials in $s$ with $q(0)=c$. By
continuity, $\|q(s)-c\|<\|c\|$ and $|u(s)-u(0)|<|u(0)|$ for $s$ near $0$.
The ultrametric equality `IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm`
then gives $\|q(s)\|=\|c\|$ and $|u(s)|=|u(0)|$. If $Δ_s(x)=z$, the pole
identity reads $q(s)=s^l u(s)\,g(x)$. Hence, for all small nonzero $s$,

$$
 \|g(x)\|=\frac{\|c\|}{|u(0)|}\,\|s\|^{-l}\qquad\text{whenever }Δ_s(x)=z.
$$

`exists_eval_ne_zero` supplies such points $z$: a nonzero multivariate
polynomial over an infinite field has a nonzero value (`MvPolynomial.funext`).
The condition `Order P k k` says exactly that some constant coefficient
$P_j(0,\cdot)$ is a nonzero polynomial. For two pole identities, a point
where the product of two such nonzero polynomials is nonzero works for both.

## Comparison of orders

`orderComparison` works over an ultrametric nontrivially normed field $K$
with an element $ϖ$, $0<\|ϖ\|<1$, such that every nonzero norm is an
integer power of $\|ϖ\|$. Assume $Δ_s$ is surjective for small nonzero $s$
and `Pole Δ v k`. Let $r\ge0$.

`exists_pair` gives a nonzero $s$ such that both $s$ and $ϖs$ satisfy a
given property holding for all small nonzero parameters, because
$s\mapsto ϖs$ maps the punctured neighbourhoods of $0$ to themselves. Choose
$z$ as above, choose such an $s$, and take $x_1,x_2$ with
$Δ_s(x_1)=z$ and $Δ_{ϖs}(x_2)=z$. Write $λ=\log\|ϖ\|<0$ and
$C=\|c\|/|u(0)|$. The formula for norms on a fibre gives

$$
 \log\|v(x_1)\|=\log C-k\log\|s\|,\qquad
 \log\|v(x_2)\|=\log C-k(λ+\log\|s\|).
$$

- *Integrality.* Suppose each $\|v(x)\|^r$ is the norm of some $w(x)\in K$.
  The elements $w(x_1),w(x_2)$ are nonzero. The norm of their quotient is
  $\|ϖ\|^m$ for an integer $m$. Taking logarithms gives
  $r(\log\|v(x_2)\|-\log\|v(x_1)\|)=mλ$, that is $(m+kr)λ=0$. So
  $kr=-m$ is an integer. It is nonnegative, hence a natural number $d$.
- *Independence.* Let $g$ satisfy `Pole Δ g l` and $\|g(x)\|=\|v(x)\|^r$
  for all $x$. Take $z$ admissible for both pole identities. With
  $C'$ the constant of $g$,
  $\log C'-l\log\|s\|=r(\log C-k\log\|s\|)$, and the same with $\log\|s\|$
  replaced by $λ+\log\|s\|$. Subtracting gives $(l-kr)λ=0$, so $l=kr$.

## Assembly

For the local field $F$, `LocalField.uniformizer F` serves as $ϖ$:
`LocalField.FiniteSubextensionsBoundedDegree.baseNorm_pos`,
`baseNorm_lt_one` and `baseNorm_eq_zpow` give $0<\|ϖ\|<1$ and the integer
powers. `gradedOrder_of_gradedLaw_filteredPole` applies `orderComparison`
with $K=F$, $Δ=$ `D.Δ`, the surjectivity above and the pole order
`D.poleOrder f`. The analytic lemmas are stated for an abstract normed field,
and the hypotheses and conclusions passed between them and $F$ involve norms
only.
