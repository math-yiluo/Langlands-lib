# Unfolding the scalar fibre of the projective involution

`Langlands.Stabilization.Descent.pgl2Scalar` proves
[`PGL2ScalarStatement`](PGL2Scalar.md). It computes the scalar sum in the
fundamental domain coordinates of that statement. For every finite set $S$
of primes, every supplied germ and every family of compatible measures,
$$
  \sum_{r\in\mathrm{Lifts}(S)} \mathrm{fibreTerm}(r)
  = \tfrac12\,\mathrm{unfolded}.
$$
The proof establishes `HasSum` for the indicated terms and then evaluates
`fibreIntegral` by `HasSum.tsum_eq`. The one factor of $1/2$ comes from the
positive real coordinate.

## Lifting a projective class

Write $M=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ and
$D=\operatorname{diag}(1,-1)$. The hypothesis
[`PGL2InvolutionStatement`](PGL2Involution.md) at $t=0$ identifies stable
conjugacy to $[M]$ with rational conjugacy in the projective group. Lift a
projective conjugator to $y\in\mathrm{GL}_2(\mathbb Q)$. Equality of
projective images leaves a scalar $r\in\mathbb Q^\times$, so the given
matrix is $y(rM)y^{-1}$. Conversely any such conjugacy projects to the
required one.

In `sign_pair`, conjugate lifts $rM$ and $sM$ have equal determinants,
so $r^2=s^2$. The reflection identity $DMD^{-1}=-M$ realizes the negative
sign. Thus `positive_lift` can change the sign of any negative scalar, and
two positive representatives must agree. Over every characteristic-zero
field in the statement, moving the invertible scalar past a matrix and
cancelling it identifies the centralizer of the lift with `upstairs`, the
centralizer of $M$.

## Integral levels and finite norms

If a conjugate of $rM$ passes `integralAt`, its entries and the entries of
its inverse have norm at most one. The two-term determinant formula and the
ultrametric inequality give the same bound for both determinants. Hence
$|r|_p^2=1$, since conjugation preserves determinant and $\det M=1$.
Conversely when $|r|_p=1$, `outside_level` checks the entries of $rM$ and
$r^{-1}M^{-1}$ directly, taking the conjugator to be the identity.

For a tuple $c=(c_p)_{p\in S}$ of nonzero local scalars, `norm_partition`
sets
$$
  r=\prod_{p\in S}p^{v_p(c_p)}\in\mathbb Q_{>0}.
$$
Each exponent is an integer. At $q$ all factors with $p\ne q$ have norm
one. The remaining factor, if present, has norm $q^{-v_q(c_q)}=|c_q|_q$.
This gives the prescribed norms in $S$ and unit norms outside. A second
positive representative divided by $r$ would have norm one at every prime.
For such a fraction in lowest terms, a prime divides the numerator exactly
when it divides the denominator, since their norms agree. Coprimality
excludes both divisibilities. Hence the denominator and the absolute
numerator are one, and positivity gives the fraction one (`rational_unit`).

## Reflection on the measured quotient

At a local field $k$ put $G=\mathrm{GL}_2(k)$ and $H=Z_G(M)$. With the
lifted test $\varphi$ chosen by `tests` from [`LocalGerm`](PGL2Germ.md),
the row is
$$
  R(c)=\int_{H\backslash G}\varphi(cg^{-1}Mg)\,d\nu(Hg).
$$
In Lean, $g$ is `q.out` for $q=Hg$. At zero the germ gives the orbit formula
for every representative, since `nearby` there equals $M$. It also gives
integrability on the product for the very same $dc$ and $\nu$. The quotient
is locally compact and second countable by the open projection from $G$,
so finiteness on compact sets gives $\sigma$-finiteness of $\nu$.
`Integrable.integral_prod_left` gives integrability of $R$ against $dc$.
Nonnegativity of $\varphi$ gives $R(c)\geq 0$ for every $c$.

The matrices in $H$ have the form $aI+bM$. Conjugation by $D$ sends this to
$aI-bM$, giving a continuous involutive group automorphism of $H$.
The closed subgroup $H$ is $\sigma$-compact and pseudometrizable, so the
Haar measure $dt$ supplied by the quotient compatibility is regular.
`RankinSelberg.measurePreserving_involutive_automorphism` gives preservation
of $dt$ because the positive Haar modulus has square one.
[`QuotientIntegration.conjugateMeasure`](../../Analysis/Local/QuotientConjugateProof.md)
then shows that $Hg\mapsto HDg$ preserves the given $\nu$. Changing variables
in the row and using $(Dg)^{-1}M(Dg)=-g^{-1}Mg$ proves $R(-c)=R(c)$.
This argument applies at every place in the product.

## The coordinate sum

At infinity multiplication by a positive $r$ preserves both the scalar
Haar measure and the positive half-line. Multiplication by $-1$ exchanges
that half-line with its complement in $\mathbb R^\times$. Evenness and
integrability of $R$ therefore give the common real piece
$\tfrac12\int R(c)\,dc$ (`real_piece`).

At each $p\in S$, `unit_piece` uses Haar translation by $r$ to replace the
integral of $R_p(cr)$ over the units by the integral of $R_p$ over
$U_p(r)=\{x:|x|_p=|r|_p\}$. These sets are closed. By `norm_partition`, the
boxes $\prod_{p\in S} U_p(r)$ form a countable disjoint cover of the whole
finite product, indexed by `Lifts S`. In `sum_boxes` the product of the rows
is integrable for the product measure by `Integrable.fintype_prod_dep`.
`hasSum_integral_iUnion` sums its integrals over the boxes. Restricting the
product measure to a box gives the product of the restricted measures by
`Measure.restrict_pi_pi`. Factoring the box integrals and the full integral
by `integral_fintype_prod_eq_prod` yields
$$
 \sum_r \prod_{p\in S}\int_{U_p(r)}R_p(x)\,dc_p(x)
 = \prod_{p\in S}\int_{\mathbb Q_p^\times}R_p(x)\,dc_p(x).
$$
The same argument includes the empty product, for which the sole positive
representative is $1$. Multiplying this `HasSum` by the common real piece
gives the claimed value. Each term is nonnegative by the local row bounds.
