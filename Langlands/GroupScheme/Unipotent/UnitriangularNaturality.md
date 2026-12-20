# Naturality of the truncated exponential under polynomial endomorphisms

Let $G$ = `G : UnitriangularEquations F n` (see `UnitriangularEquations`) with tangent space
$\mathfrak u$ = `G.lie`, and write $\exp$, $\log$ for `uexp F n`, `ulog F n`.

## Polynomial maps

For a family $P=(P_{ij})$ of polynomials in the matrix entries, `polyMap P g` is the matrix
$(P_{ij}(g))$ over any commutative $F$-algebra, and `polyDiff P` is its differential at $1$,
$Y\mapsto\bigl(\sum_p\partial_pP_{ij}(1)\,Y_p\bigr)_{ij}$. If $P(1)=1$, then
$P(1+\varepsilon Y)=1+\varepsilon\,dP(Y)$ over the dual numbers (`polyMap_dualMat_one`).

A `PolyEndo G` is such a family that maps solutions to solutions and is multiplicative on
solutions, over every commutative $F$-algebra. Then $P(1)=1$ (`map_one`: $P(1)$ is a
unitriangular idempotent, hence $1$), and `diff` = $dP$ maps $\mathfrak u$ to itself
(`diff_mem_lie`, via `mem_lie_iff`). `diffLie` is its restriction to $\mathfrak u$.

## Naturality

Let $F$ have characteristic zero and $Y\in\mathfrak u$.

* `polyMap_uexp`: $P(\exp Y)=\exp(dP\,Y)$. Over the polynomial ring $F[t]$, the matrix
  $c(t)=P(\exp(tY))$ satisfies $c'=c\cdot dP(Y)$ (`derivative_polyMap_expPath`). This is the
  $\varepsilon$-coefficient of the identity
  $P(g+\varepsilon gY)=P(g)+\varepsilon P(g)\,dP(Y)$ at the solution $g=\exp(tY)$
  (`polyMap_dualMat_mul`), which follows from multiplicativity applied to $g$ and
  $1+\varepsilon Y$. The path $\exp(t\,dP\,Y)$ satisfies the same equation
  (`derivative_expPath`), and both are $1$ at $t=0$. Polynomial solutions of $c'=cA$ with
  constant $A$ are determined by $c(0)$ in characteristic zero (`eq_of_derivative_eq_mul`:
  compare coefficients degree by degree). Evaluating at $t=1$ gives the claim.
* `diff_ulog`: $dP(\log g)=\log P(g)$ for a solution $g$ over $F$, from the previous item at
  $Y=\log g\in\mathfrak u$ (`ulog_mem_lie`) and `uexp_ulog`, `ulog_uexp`. Hence
  `diff_ulog_uexp_mul` and, by induction, `pow_diff_ulog_uexp_mul`:
  $dP^m\log(\exp a\exp b)=\log(\exp(dP^ma)\exp(dP^mb))$ for $a,b\in\mathfrak u$.
* `diff_diff_of_inverse`, `diffLie_injective_of_inverse`: if a second polynomial
  endomorphism $Q$ inverts $P$ on rational solutions, then $dQ\,dP=\mathrm{id}$ on
  $\mathfrak u$ (apply $\log$ to $Q(P(\exp Y))=\exp Y$), so $dP$ is injective on $\mathfrak u$.

## The flag of a polynomial endomorphism

`flag k` is the subspace of $Y\in\mathfrak u$ with $dP^m(Y)\in$ `nfilt F n k` for all
$m\ge0$: the largest $dP$-stable subspace of $\mathfrak u$ inside the $k$-th superdiagonal
filtration step. It is all of $\mathfrak u$ for $k=0,1$ (`flag_zero`, `flag_one`), zero for
$k=n$ (`flag_eq_bot`), decreasing (`flag_antitone`) and mapped into itself by $dP$
(`map_diffLie_flag_le`). If $dP$ is injective on $\mathfrak u$, it maps each step onto itself
(`map_diffLie_flag`), by finite dimension.

`logMul a b` is the tangent vector $\log(\exp a\exp b)$, the product in exponential
coordinates. `PolyEndo.logMul_perturb_mem_flag`: for $a,b\in\mathfrak u$ and
$w_a,w_b$ in `flag k`,

$$
\mathrm{logMul}(a+w_a,b+w_b)-\mathrm{logMul}(a,b)-(w_a+w_b)\in\texttt{flag}\,(k+1).
$$

For $k=0$ this holds as `flag 1` is everything. For $k\ge1$, apply $dP^m$: by
`pow_diff_ulog_uexp_mul` the left side becomes the same expression for
$dP^ma,dP^mb,dP^mw_a,dP^mw_b$, and `ulog_uexp_mul_perturb_mem_nfilt` puts it in
`nfilt F n (k + 1)`.
