# Lifting along polynomial maps over power series

`Langlands.AffineJet.polynomialLifting` proves `PolynomialLiftingStatement`
from `Langlands.Algebra.AffineJet.PolynomialLifting`. Let $k$ be a field,
$J$ a finite type with decidable equality, and $L = (k[[X]])^J$. The universes
of $k$ and $J$ are independent. Write $f$ for the map `evalArc f` induced by
a tuple of polynomials over $k[[X]]$ and $D_z$ for `jacobianAt f z`.
If $\operatorname{ord}_X(\det D_x) = d < M$, then

$$
f(x + X^M L) = f(x) + D_x(X^M L) \supseteq f(x) + X^{M+d} L.
$$

This is Lemma 10.3.1 of Goresky, Kottwitz and MacPherson,
*Codimensions of root valuation strata*, arXiv math/0601197v1, §10.3,
pp. 21–22 (`gkm-root-valuation-strata-math-0601197v1`, PDF SHA-256
`6510e4a518d897b1e1018bc21791b3f467ecfc9b35249103c1fd9a05892e812b`).
The successive approximations in the proof work over any field.

## Linear equations and first-order expansion

Two facts give the estimates used throughout. Congruences of arcs are
coordinatewise.

* For a matrix $A$ whose determinant has order $d$,
  `JetKernel.exists_mul_eq_X_pow` in `Langlands.Algebra.AffineJet.JetKernelProof`
  supplies a matrix $B$ with $AB=BA=X^d I$. For $v=X^{d+K}w$ this gives
  $A(X^K B w)=v$. Thus `JetKernel.exists_mulVec_eq` solves $Ah=v$ with
  $h\in X^K L$ whenever $v\in X^{d+K}L$, as in (10.3.1).
* For $h\in X^K L$, `firstOrder` in `Langlands.Algebra.AffineJet.FirstOrderProof`
  gives $f(z+h)-f(z)-D_z h\in X^{2K}L$, which is (10.3.2).

If $x'=x+h$ with $h\in X^M L$, apply the second fact at $x$.
The remainder belongs to $X^{2M}L$, so the first fact writes it as
$D_x h_1$ for $h_1\in X^{2M-d}L\subseteq X^M L$. This gives
$f(x')=f(x)+D_x(h+h_1)$ and proves one inclusion. The same linear
solvability with $K=M$ gives $X^{M+d}L\subseteq D_x(X^M L)$.

## Lifting a point of the affine linear image

Fix $y=f(x)+D_x h$ with $h\in X^M L$. The initial approximation $z_0=x+h$
has $y-f(z_0)\in X^{2M}L$ by `firstOrder`. This $z_0$ is the $x_1$ of GKM.
At index $n$ the Lean proof retains the error exponent $2M+n$, which is
at least $M+d+n+1$ in (10.3.4). The following lemmas are in the namespace
`Langlands.AffineJet.Lifting`.

1. `jacobianOrder_eq_of_dvd_sub` shows that the determinant order stays $d$
   throughout $x+X^M L$. Apply `FirstOrder.eval_sub_dvd` to the partial
   derivatives. The matrices agree modulo $X^M$, hence so do their determinants
   by `det_sub_dvd`, which applies `RingHom.map_det` to the quotient map.
   In particular the coefficients through degree $d$ agree, so
   `order_eq_of_X_pow_dvd_sub` gives the claim.
2. In `newton_step`, suppose $z_n\in x+X^M L$ and $y-f(z_n)\in X^{2M+n}L$.
   Solve $D_{z_n}\delta=y-f(z_n)$ with $\delta\in X^K L$, where
   $K=2M+n-d$. Since $d<M$, we have $K\ge M+n+1$ and $2K\ge 2M+n+1$.
   Thus $z_{n+1}=z_n+\delta$ stays in the same congruence class, and its
   error is the negative of the first-order remainder, in $X^{2K}L$.
3. `newton_limit` iterates this step. For $m\ge n$ the successive corrections
   give $z_m\equiv z_n\pmod{X^{n+1}}$. Define $x'$ by taking its coefficient
   of degree $r$ from $z_r$ in each coordinate. Then $x'$ agrees with $z_n$
   through degree $n$, and in particular $x'\in x+X^M L$. By
   `FirstOrder.eval_sub_dvd`, $f(x')$ agrees with $f(z_n)$ modulo $X^n$.
   The error bound on $z_n$ now makes $f(x')-y$ divisible by every power of
   $X$. Each coefficient vanishes by `eq_zero_of_forall_X_pow_dvd`, giving
   $f(x')=y$ and the reverse inclusion.
