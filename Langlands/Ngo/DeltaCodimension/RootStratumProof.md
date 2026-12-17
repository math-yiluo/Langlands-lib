# The root valuation stratum as an image of twisted Cartan arcs

The theorem `Langlands.Ngo.DeltaCodimension.rootStratumImage` proves
`RootStratumImageStatement` of the module
`Langlands.Ngo.DeltaCodimension.RootStratum`. That statement is the
coordinate form of the description of a stratum in the quotient in
Goresky–Kottwitz–MacPherson, *Codimensions of root valuation strata*,
§§7.1–7.3. Let $n$ be the rank of the character lattice, $\ell$ the order
of $w$ and $t=u^\ell$. Fix a lattice basis $B$, a twisted basis $E$ and
polynomials $g$ with `E.IsTwist (cartanBasis k B) (F.polynomial B) g`. With
$S$ = `E.sourceArcs (rootForm k P) m`, the theorem gives

1. `rootStratum F w ζ m = evalArc g '' S`;
2. for every $a\in k[[t]]^n$ the set of $x\in S$ with $g(x)=a$ is finite.

The proof does not use the hypotheses that $k$ is algebraically closed,
that its characteristic is good for the base $b$, or that the root datum
is reduced, and no discriminant hypothesis enters. The auxiliary lemmas
below are stated over an arbitrary field.

## Expansion and evaluation

`powerSeries_expand_injective`: substituting $u^\ell$ for the parameter,
`PowerSeries.expand ℓ`, is injective for $\ell\neq 0$, since coefficient
$\ell r$ of the expansion is coefficient $r$ of the series.

`coeff_X_pow_mul_expand`: for $0\le s<\ell$, coefficient $r$ of
$u^s\,p(u^\ell)$ is coefficient $\lfloor r/\ell\rfloor$ of $p$ if
$s=r\bmod \ell$, and zero otherwise.

`TwistedBasis.eval_matrix_form`: evaluating row $j$ of the twisted
substitution, $\sum_a (E.\mathrm{matrix}\ B)_{ja}Z_a$, at the expanded series
$x_a(u^\ell)$ gives coordinate $j$ in the basis $B$ of the vector series
`E.expand x`. This is a coefficientwise computation with the previous
lemma.

`TwistedBasis.expand_evalArc`: if `E.IsTwist B f g`, then for every
$x\in k[[t]]^n$ and every $i$, the series $g_i(x)(u^\ell)$ is $f_i$
evaluated at `seriesCoordinates B (E.expand x)`. The proof maps the
defining identity $g_i(u^\ell,Z)=f_i(E.\mathrm{matrix}\ B\cdot Z)$ along
evaluation at $x(u^\ell)$ and applies the previous lemma.
No invariance of $f$ is used. This is the evaluation identity in
`TwistedPolynomialStatement` of the module
`Langlands.Algebra.RootValuation.TwistedPolynomial`, stated there for
invariant tuples.

## Coordinates on the split Cartan

`toralArc_ι`: on a linear function $z\in k\otimes X$, `toralArc y` takes the
value $\sum_j y_j(z)u^j$.

`toralArc_eq_eval₂`: for a lattice basis $B$ and every polynomial function
$q$ on the Cartan, `toralArc y q` is the polynomial `toralCoordinates k B q`
evaluated at the series `seriesCoordinates (cartanBasis k B) y`. Both sides
are $k$-algebra maps on the symmetric algebra and agree on the basis
$1\otimes B_i$: the coordinate of a functional in the dual basis
`cartanBasis k B` is its value on $1\otimes B_i$.

`expand_invariantArc_evalArc`: for $E$, $g$ as above, every
$x\in k[[t]]^n$ and every invariant $p$, the expansion in $u$ of
`invariantArc F (evalArc g x) p` is `toralArc (E.expand x) p`. Both sides
are $k$-algebra maps on the invariants. After composition with
`F.equiv` they are determined by the generators $X_i$. On $X_i$ the left side
is $g_i(x)(u^\ell)$ and the right side, by `toralArc_eq_eval₂`, is
`F.polynomial B i` evaluated at `seriesCoordinates (cartanBasis k B) (E.expand x)`.
They agree by `TwistedBasis.expand_evalArc`.

`invariantArc_equiv_X`: `invariantArc F a` takes the value $a_i$ on the
generator `F.equiv (X i)`.

## The Weyl orbit polynomial

For a function $z$ on the Cartan, `orbitPolynomial z` is
$\prod_{\sigma}(T-\sigma z)$ over the Weyl group. It is monic
(`orbitPolynomial_monic`) and vanishes at $z$, from the factor of the
identity (`eval_orbitPolynomial`). Each $\tau$ permutes its factors, so its
coefficients are invariant (`coeff_orbitPolynomial_mem`), and it is the
image of a polynomial over `toralInvariants k P`
(`orbitPolynomial_mem_lifts`).

## Proof of the theorem

Image. If $x\in S$, then $y=$ `E.expand x` lies in the twisted Cartan
stratum by definition of $S$, and `expand_invariantArc_evalArc` shows that
$g(x)$ lies in `rootStratum F w ζ m` with witness $y$. Conversely let $a$ lie
in the stratum with witness $y$. Since $y$ is a twisted arc,
`TwistedBasis.range_expand` gives $x$ with `E.expand x = y`, and then
$x\in S$. For each $i$, the defining identity of the stratum on the
generator `F.equiv (X i)` and `expand_invariantArc_evalArc` give
$a_i(u^\ell)=g_i(x)(u^\ell)$, so $a_i=g_i(x)$ by injectivity of expansion.

Finite fibres. Fix $a$ and put $z_i=1\otimes B_i$. Choose polynomials $Q_i$
over the invariants lifting `orbitPolynomial z_i`, and let $R_i$ be the image
of $Q_i$ under the composite of `invariantArc F a` with expansion. The map
$\Theta$ sending $x$ to the family of series `toralArc (E.expand x)` $z_i$
is injective: its coefficients are the values of the vectors of
`E.expand x` on the basis $1\otimes B_i$ of $k\otimes X$, and `E.expand`
is injective (`TwistedBasis.expand_injective`). Let $x\in S$ with
$g(x)=a$, and let $\varphi$ = `toralArc (E.expand x)`. By
`expand_invariantArc_evalArc`, $\varphi$ agrees on the invariants with the
composite of `invariantArc F a` and expansion, so the image of
`orbitPolynomial z_i` under $\varphi$ is $R_i$. Hence $R_i$ is monic,
thus nonzero, and $\varphi(z_i)$ is one of its roots in the domain
$k[[u]]$. So $\Theta$ maps the fibre into the finite product of the root
sets of the $R_i$, and the fibre is finite.
