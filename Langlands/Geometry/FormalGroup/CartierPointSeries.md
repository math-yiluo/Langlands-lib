# The series associated to a point

Let $A$ be a finite-dimensional commutative and cocommutative bialgebra over
a field $k$, and let $p$ be prime. Write $D$ for its convolution dual
`FiniteDual.Dual k A`. The construction `CartierSeries.pointSeries` converts
an algebra homomorphism $\varphi:A\to C_p(k)$ into a series $X$ in $C_p(D)$
by transposing coefficient extraction. Thus `coeff_pointSeries` gives
$$
X_q(a) = [T^q]\varphi(a).
$$
This is a linear functional since multiplication by a constant series acts
coefficientwise. Its support as $q$ varies is contained in the union of the
supports for the finitely many basis vectors. That union is partially well
ordered in the reverse order, and all nonzero terms have allowed exponents.
Equality on every coefficient recovers the point (`pointSeries_injective`).
Precomposition with a bialgebra map acts by the dual map on coefficients
(`pointSeries_comp`).

Two identities follow by combining the convolution in `CartierSeries` with
the tensor pairing in `FiniteDualAlgebra`.

* `pointSeries_comul` gives $\Delta_D X=\iota_1(X)\iota_2(X)$ with all
  three maps acting on coefficients. Pairing the coefficient at $q$ with
  $a\otimes b$ reduces the identity to the coefficient at $q$ of
  $\varphi(ab)=\varphi(a)\varphi(b)$.
* `pointSeriesHom` carries convolution of points to multiplication of series.
  For a pair $\varphi,\psi$ and a fixed $q<p$, the finite set of contributing
  index pairs for their two series works simultaneously for the scalar
  products $\varphi(a)\psi(b)$ for all $a,b$. Tensor induction on the
  coproduct in $A$ then reduces the product formula to the scalar convolution
  for a pure tensor. The counit point gives the constant series one.
