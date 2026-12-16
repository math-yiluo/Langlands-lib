# Jacobians, lifting and jet fibres of polynomial maps over power series

This module states the algebraic results of Goresky, Kottwitz and MacPherson,
*Codimensions of root valuation strata*, arXiv math/0601197v1, §§10.1–10.5,
pp. 20–24 (source `gkm-root-valuation-strata-math-0601197v1`), on a polynomial
map $f : L \to L$, $L = \mathcal O^n$, $\mathcal O = k[[\epsilon]]$. It works in
the coefficient coordinates of `Langlands.Algebra.AffineJet`: an arc is a tuple
`J → PowerSeries k`, an `N`-jet is a tuple `J × Fin N → k`, `truncate N` reads
off the coefficients of degrees below `N`, `lift` fills in zeros, and
`evalArc f` and `evalJet N f` are the maps of arcs and of `N`-jets given by a
family `f : J → MvPolynomial J (PowerSeries k)`. The index type `J` is any
finite type with decidable equality; GKM's affine $n$-space is `J = Fin n`.
The file contains definitions and statements only; it proves none of the
statements.

## Definitions

- `jacobian f` is the Jacobian matrix of a family `f : I → MvPolynomial J R`
  over a commutative semiring: the entry `(i, j)` is `MvPolynomial.pderiv j (f i)`,
  so the row of index `i` is the gradient of `f i`. This is the differential
  $d\mathbf f \in M_n A$ of GKM §10.1, with the convention that
  $D_x h$ is the matrix–vector product `(jacobianAt f x).mulVec h`, i.e.
  $(D_x h)_i = \sum_j \partial f_i/\partial X_j(x)\, h_j$.
- `jacobianAt f x` is this matrix evaluated at an arc `x`, the matrix $D_x$ of
  GKM §10.1.
- `jacobianOrder f x : ℕ∞` is `PowerSeries.order` of the determinant of
  `jacobianAt f x`. It is GKM's $d(x) = \operatorname{val} g(x)$ with
  $g = \det(d\mathbf f)$; it equals `⊤` exactly when the determinant vanishes,
  matching $d(x) = +\infty$.
- `jetLinearMap N A`, for a matrix `A : Matrix I J (PowerSeries k)`, is the
  `k`-linear map on `N`-jets sending `z` to `truncate N (A.mulVec (lift z))`.
  Since multiplication by `A` preserves $\epsilon^N L$, this is the reduction
  $A_N : L/\epsilon^N L \to L/\epsilon^N L$ of GKM §10.2 in coefficient
  coordinates, and `LinearMap.ker (jetLinearMap N A)` is $\ker(A_N)$.
- `fibreComponent N f x` is the affine subspace of `N`-jets through
  `truncate N x` with direction `LinearMap.ker (jetLinearMap N (jacobianAt f x))`.
  For `2 * e < N` and Jacobian order at most `e` at `x`, this is the set
  $A_x = \pi_N(x) + \epsilon^M V_{\pi_M(x)}$, $M = N - e$, of GKM §10.5: there
  $\epsilon^M V_{\pi_M(x)}$ is identified with $\ker D_{x,N}$ by Lemma 10.2.2.
  The module uses $\ker D_{x,N}$ directly and does not introduce $V_x$.

## Statements

- `JetKernelStatement` (GKM Lemma 10.2.2, p. 20, its first two assertions).
  For a field `k`, a square matrix `A` of power series whose determinant has
  order `d : ℕ`, and `d ≤ N`, the kernel of `jetLinearMap N A` has `finrank`
  equal to `d`, and every element of it has vanishing coordinates `(j, r)` for
  all `r < N - d`, i.e. it lies in $\epsilon^{N-d}L/\epsilon^N L$. The third
  assertion of the lemma, the identification of $\ker(A_N)$ with $\ker(A_d)$
  under $\epsilon^{N-d}L/\epsilon^N L \cong L/\epsilon^d L$, is not stated.
- `FirstOrderStatement` (GKM display (10.3.2), p. 21). Over any commutative
  ring `k`, for a family `f : I → MvPolynomial J (PowerSeries k)`, an arc `x`
  and an increment `h` all of whose coordinates are divisible by $\epsilon^M$,
  each coordinate of `evalArc f (x + h) - evalArc f x - (jacobianAt f x).mulVec h`
  is divisible by $\epsilon^{2M}$. GKM call this obvious; it is stated
  separately because both the lifting lemma and the fibre lemma use it.
- `PolynomialLiftingStatement` (GKM Lemma 10.3.1, p. 21). For a field `k`, an
  arc `x` with `jacobianOrder f x = d` for a natural number `d` (so
  $g(x) \ne 0$) and `d < M`, the image under `evalArc f` of the arcs congruent
  to `x` modulo $\epsilon^M$ (coordinatewise divisibility of the difference by
  `X ^ M`) is exactly the set of `evalArc f x + (jacobianAt f x).mulVec h` with
  every coordinate of `h` divisible by `X ^ M`, i.e. $f(x) + D_x\epsilon^M L$;
  and it contains every arc congruent to `evalArc f x` modulo $\epsilon^{M+d}$.
- `ImageAdmissibleStatement` (GKM Proposition 10.4.1, p. 22). For a field `k`,
  natural numbers `M`, `e`, `N` with `2 * e < N` and `M + e ≤ N`, and a set `Z`
  of arcs with `Admissible M Z` and `jacobianOrder f z ≤ e` for all `z ∈ Z`, the
  image `evalArc f '' Z` is `Admissible N`. GKM ask for `N` positive and
  $N \ge M + e$, $N > 2e$; positivity follows from `2 * e < N`. Since
  `Admissible M` includes `M = 0`, the case `M = 0` is part of the statement.
- `JetFibreStatement` (GKM Lemma 10.5.1, pp. 23–24, for a set of constant
  Jacobian order). Let `k` be a field, `2 * e < N`, `Z` a set of arcs with
  `Admissible (N - e) Z` and `jacobianOrder f z = e` for every `z ∈ Z`, and `y`
  an arc. Then:
  1. the set of `N`-jets `w ∈ truncate N '' Z` with
     `evalJet N f w = truncate N y` equals the union, over the arcs `x ∈ Z`
     with `evalArc f x = y`, of the affine subspaces `fibreComponent N f x`;
     each of these contains `truncate N x`;
  2. for every `x ∈ Z` the direction of `fibreComponent N f x` has `finrank`
     equal to `e`;
  3. if `truncate (N - e)` is injective on `{x | x ∈ Z ∧ evalArc f x = y}`, the
     affine subspaces `fibreComponent N f x` for `x` in this set are pairwise
     disjoint.

## Relation to the source

GKM work with $k$ algebraically closed and $\mathbf f : \mathbb A^n \to \mathbb A^n$.
The statements here assume only that `k` is a field (the first-order expansion
holds over any commutative ring); algebraic closure is not used by the
arguments of §10, and the statements specialize to the source's setting with
`J = Fin n`. The coordinatewise divisibility sets are GKM's cosets
$x + \epsilon^M L$, and `Admissible` is the admissibility of GKM §5 for
$X = \mathbb A^n$ as defined in `Langlands.Algebra.AffineJet`.

`JetFibreStatement` is a restricted form of Lemma 10.5.1. GKM's hypothesis in
part (2), that the whole fibre $f_N^{-1}(\bar y)$ lies in
$(L/\epsilon^N L)_{\le e}$, is replaced by conditions on `Z` alone: the fibre
considered is the part of $f_N^{-1}(\bar y)$ inside the `N`-jet image of `Z`,
and the exact solutions are those in `Z`. The argument of GKM applies
unchanged: an `N`-jet in the image of `Z` over $\bar y$ lifts by Lemma 10.3.1
with $M = N - e$ to an exact solution congruent to it modulo $\epsilon^{N-e}$,
which lies in `Z` by `(N - e)`-admissibility, and Lemma 10.2.2 with (10.3.2)
(using $2(N - e) \ge N$) identifies the jets over $\bar y$ near that solution
with the affine subspace. GKM also deduce finiteness of $f^{-1}(y)$ from
étaleness; that geometric step is not part of this module, and the union is
stated without assuming the exact fibre finite. Part (3) is GKM's part (3)
restricted to the exact solutions in `Z`. Part (1) of GKM for points of order
less than `e` is not stated.

The vector bundle of GKM §10.6 and Lemma 10.2.1 are not part of this module.
