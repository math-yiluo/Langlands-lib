# Completed coordinates of the extended coefficients in the quadratic field case

Let \(F\) be a nonarchimedean local field of characteristic zero and \(D\) an
`UnramifiedSimilitudeDatum F n`: a base `SimilitudeModel F n` with coefficient algebra
\(M\) (two-dimensional over \(F\), with coefficient conjugation \(m\mapsto\bar m\) whose
fixed algebra is the image of the scalars), a cyclic unramified étale algebra \(L\) of
degree \(d\) (`D.degree`) with generator \(\sigma\) (`D.generator`), and an extended model
whose coefficient algebra \(M_L\) is identified with \(L\otimes_F M\)
(`D.tensorCoordinates`, \(s\otimes m\mapsto s\cdot m\)). The Galois action \(\theta\) on
\(M_L\) (`D.coefficientAction`) is \(\sigma\otimes 1\), and the coefficient conjugation of
\(M_L\) is \(1\otimes(m\mapsto\bar m)\). Write \(\breve F\) for the fraction field of the
completed maximal unramified integers `Integers F`, \(\mathrm{Fr}\) for arithmetic
Frobenius on it (`fractionArithmeticFrobenius F`), and \(F\to\breve F\) for
`completedBaseFieldMap F`.

In the base change of R. E. Kottwitz, *Base change for unit elements of Hecke algebras*,
Compositio Math. 60 (1986), §§1 and 4, printed pp. 240–244 and 249–250
(`kottwitz-1986-base-change-unit-elements`), the unitary similitude group over \(L\) is
compared, after extension of scalars to \(\breve F\), with a product of copies of a group
over \(\breve F\) on which \(\theta\) acts as a cyclic shift whose last step is Frobenius.
This file provides the coefficient part of that comparison when \(M\) is a field (the
unramified quadratic extension of \(F\)): ring maps \(M_L\to\breve F\) that a power of
\(\theta\) shifts cyclically, with the conjugation entering at the wrap.

## Definitions

- `pairFrobenius F` is the map \((u,v)\mapsto(\mathrm{Fr}\,v,\mathrm{Fr}\,u)\) of
  \(\breve F\times\breve F\): Frobenius followed by exchange of the entries. Under
  \(M\otimes_F\breve F\cong\breve F\times\breve F\), \(m\otimes y\mapsto(\iota(m)y,
  \iota(\bar m)y)\), it is the map \(1\otimes\mathrm{Fr}\).
- `UnramifiedSimilitudeDatum.FieldCompletedCoordinates D` is the structure of: natural
  numbers \(k,f,j\) with \((k+1)f=d\) and \(j\) prime to \(d\), and ring maps
  \(\Psi_r:M_L\to\breve F\) for \(r=0,\dots,k\) (`coord`), such that
  - (`coord_baseScalar`) \(\Psi_r\) restricts on the scalars \(F\subset L\subset M_L\) to
    \(F\to\breve F\);
  - (`coord_shift`) \(\Psi_r(\theta^j y)=\Psi_{r+1}(y)\) for \(r<k\);
  - (`coord_wrap`) \(\Psi_k(\theta^j y)=\mathrm{Fr}(\Psi_0(\bar y))\);
  - (`eq_zero`) if \(\Psi_r(y)=\Psi_r(\bar y)=0\) for all \(r\), then \(y=0\);
  - (`descent`) for families \(u,v\) in \(\breve F\) indexed by \(r\) such that each pair
    \((u_r,v_r)\) is fixed by the \(f\)-th iterate of `pairFrobenius F`, some \(y\in M_L\)
    has \(\Psi_r(y)=u_r\) and \(\Psi_r(\bar y)=v_r\) for all \(r\).

## Statements

- `ringEquiv_pair_coeff`: in a field \(K\) with a ring automorphism \(\tau\) exchanging
  two elements \(\beta\ne\beta'\), the coordinates
  \(a(x,y)=(x\beta'-y\beta)/(\beta'-\beta)\) and \(b(x,y)=(y-x)/(\beta'-\beta)\) satisfy
  \(a(\tau y,\tau x)=\tau(a(x,y))\) and \(b(\tau y,\tau x)=\tau(b(x,y))\).
- `solve_pair`: for \(\beta\ne\beta'\), \(a(u,v)+b(u,v)\beta=u\) and
  \(a(u,v)+b(u,v)\beta'=v\).
- `fractionArithmeticFrobenius_pow_succ_apply`: \(\mathrm{Fr}^{m+1}x=\mathrm{Fr}^m(\mathrm{Fr}\,x)\).
- `fixed_of_pairFrobenius_iterate`: if \(g:\breve F\times\breve F\to\breve F\) satisfies
  \(g\circ\)`pairFrobenius F`\(=\mathrm{Fr}\circ g\) and \(p\) is fixed by the \(m\)-th
  iterate of `pairFrobenius F`, then \(g(p)\) is fixed by \(\mathrm{Fr}^m\).
- `UnramifiedEtaleCoordinates.exists_completedCycleCoordinates`: if \(\sigma\) generates a
  cyclic algebra \(L\) of degree \(d\) with unramified étale coordinates, there are
  \(k,f,j\) with \((k+1)f=d\), \(j\) prime to \(d\), and ring maps
  \(\kappa_r:L\to\breve F\) (\(r=0,\dots,k\)) restricting to \(F\to\breve F\) on \(F\),
  with \(\kappa_r(\sigma^j x)=\kappa_{r+1}(x)\) for \(r<k\),
  \(\kappa_k(\sigma^j x)=\mathrm{Fr}(\kappa_0(x))\), \(x=0\) whenever all
  \(\kappa_r(x)=0\), and every family \((z_r)\) of \(\mathrm{Fr}^f\)-fixed elements of
  \(\breve F\) equal to \((\kappa_r(x))_r\) for some \(x\in L\).
- `UnramifiedSimilitudeDatum.exists_coefficientConjugation_ne`: some \(\alpha\in M\) has
  \(\bar\alpha\ne\alpha\).
- `UnramifiedSimilitudeDatum.exists_scalar_add_scalar_mul`: if \(\bar\alpha\ne\alpha\),
  every \(m\in M\) is \(a+b\alpha\) with \(a,b\in F\).
- `UnramifiedSimilitudeDatum.exists_upper_decomposition`: if \(\bar\alpha\ne\alpha\),
  every \(y\in M_L\) is \(x_0+x_1\alpha\) with \(x_0,x_1\in L\).
- `UnramifiedSimilitudeDatum.coefficientAction_pow_extend`: \(\theta^m(m')=m'\) for
  \(m'\in M\). (The companion \(\theta^m(s)=\sigma^m(s)\) for \(s\in L\) is the
  Library's `UnramifiedSimilitudeDatum.coefficientAction_pow_scalar`, and the involutivity of
  coefficient conjugation is `SimilitudeModel.coefficientConjugation_involutive`; both are
  imported.)
- `UnramifiedSimilitudeDatum.upper_conj_scalar`: the conjugation of \(M_L\) fixes \(L\).
- `UnramifiedSimilitudeDatum.exists_upperRingHom`: for a commutative ring \(K\), a ring map
  \(\varphi:F\to K\), and ring maps \(\kappa:L\to K\), \(\iota:M\to K\) restricting to
  \(\varphi\) on \(F\), there is a ring map \(\Psi:M_L\to K\) with
  \(\Psi(s\cdot m)=\kappa(s)\iota(m)\).
- `UnramifiedSimilitudeDatum.nonempty_fieldCompletedCoordinates_of`: if `Integers F` is a
  domain, an injective ring map \(\iota:M\to\breve F\) restricting to \(F\to\breve F\) with
  \(\mathrm{Fr}\circ\iota=\iota\circ(m\mapsto\bar m)\), together with maps \(\kappa_r\) as
  in `exists_completedCycleCoordinates` for \(\sigma\), give
  `FieldCompletedCoordinates D`.
- `UnramifiedSimilitudeDatum.nonempty_fieldCompletedCoordinates`: if \(M\) is a field,
  `FieldCompletedCoordinates D` is nonempty.

## Proofs

`ringEquiv_pair_coeff` and `solve_pair` are computations in the field: \(\tau\) sends
\(\beta'-\beta\) to \(\beta-\beta'\), and both identities reduce to polynomial identities
after clearing the denominator. `fixed_of_pairFrobenius_iterate` shows
\(g(P^m p)=\mathrm{Fr}^m(g(p))\) for \(P=\)`pairFrobenius F` by induction on \(m\).

`exists_completedCycleCoordinates` takes the data of
`UnramifiedEtaleCoordinates.exists_frobeniusCycle`: a component field \(B\), an
\(F\)-algebra isomorphism \(c:L\cong B^{k+1}\) with \(c(\sigma^j x)_r=c(x)_{r+1}\) for
\(r<k\) and \(c(\sigma^j x)_k=c_B(c(x)_0)\), and a Frobenius embedding \(T:B\to\breve F\)
with \(\mathrm{Fr}\circ T=T\circ c_B\), whose image is the \(\mathrm{Fr}^f\)-fixed field
and which is the canonical map on the integers of \(F\). It sets
\(\kappa_r=T\circ\mathrm{pr}_r\circ c\). The restriction to \(F\) is
`FrobeniusFieldEmbedding.fieldMap_algebraMap`; joint injectivity follows from
injectivity of \(c\) and \(T\); for descent, each \(z_r\) is \(T(y_r)\) and
\(x=c^{-1}(y)\).

`exists_coefficientConjugation_ne`: if the conjugation fixed every coefficient, every
coefficient would be a scalar (`fixedCoefficients`), so the \(F\)-linear map
\(F\to M\) would be onto and \(M\) would have dimension at most one, contradicting
dimension two (`D.quadratic`). `exists_scalar_add_scalar_mul`: \(1,\alpha\) are linearly
independent, since \(\alpha=-s/t\) would be a scalar and hence fixed, so they span \(M\)
by dimension two. `exists_upper_decomposition` follows by induction on tensors through
`D.tensorCoordinates`, using \(s\otimes(a+b\alpha)\mapsto sa+sb\alpha\).
`exists_upperRingHom` makes \(K\) an \(F\)-algebra through \(\varphi\) and composes the
tensor product lift `Algebra.TensorProduct.lift` of \(\kappa\) and \(\iota\) with the
inverse of `D.tensorCoordinates`.

`nonempty_fieldCompletedCoordinates_of`: let \(\Psi_r\) be `exists_upperRingHom` for
\(\kappa_r\) and \(\iota\), so \(\Psi_r(x_0+x_1m)=\kappa_r(x_0)+\kappa_r(x_1)\iota(m)\).
Choose \(\alpha\) with \(\bar\alpha\ne\alpha\) and put \(\beta=\iota(\alpha)\),
\(\beta'=\iota(\bar\alpha)=\mathrm{Fr}\,\beta\); then \(\mathrm{Fr}\,\beta'=\beta\) and
\(\beta\ne\beta'\) by injectivity of \(\iota\). Writing \(y=x_0+x_1\alpha\), one has
\(\bar y=x_0+x_1\bar\alpha\) and \(\theta^j y=\sigma^j x_0+\sigma^j x_1\,\alpha\). Then
the restriction to \(F\) is that of \(\kappa_r\); the shift is that of the \(\kappa_r\);
the wrap is
\(\Psi_k(\theta^jy)=\mathrm{Fr}\,\kappa_0(x_0)+\mathrm{Fr}\,\kappa_0(x_1)\,\beta=
\mathrm{Fr}(\kappa_0(x_0)+\kappa_0(x_1)\beta')=\mathrm{Fr}(\Psi_0(\bar y))\). If all
\(\Psi_r(y)\) and \(\Psi_r(\bar y)\) vanish, subtracting gives
\(\kappa_r(x_1)(\beta'-\beta)=0\), so \(x_1=0\) and then \(x_0=0\) by joint injectivity.
For descent, the elements \(a(u_r,v_r)\) and \(b(u_r,v_r)\) of `ringEquiv_pair_coeff`
(for \(\tau=\mathrm{Fr}\)) are \(\mathrm{Fr}^f\)-fixed by
`fixed_of_pairFrobenius_iterate`, hence equal to \(\kappa_r(x_0)\) and \(\kappa_r(x_1)\)
for some \(x_0,x_1\in L\), and \(y=x_0+x_1\alpha\) has the required coordinates by
`solve_pair`.

`nonempty_fieldCompletedCoordinates`: `fixedPoints_arithmeticFrobenius_pow` shows that
`Integers F` is a domain, `SimilitudeModel.exists_fieldCoefficientEmbedding` gives
\(\iota\), which is injective because \(M\) is a field, and
`exists_completedCycleCoordinates` for `D.cyclic` gives the \(\kappa_r\).
