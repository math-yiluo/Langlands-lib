# Nonvanishing of standard genuine intertwining operators

This module proves that the standard intertwining operators between genuine
principal series of a Kazhdan–Patterson cover of \(\mathrm{GL}_{s+1}(F)\)
are nonzero. It covers convergent integrals, operators with their poles
cleared at a point where the regularizing factor does not vanish, and a
convergent operator composed after such an operator along a length-additive
product. Each proof evaluates the operator on one test vector at one point.

Throughout, \(\tilde G\) is the extension of \(\mathrm{GL}_{s+1}(F)\) by
the \(n\)-th roots of unity with the open-splitting topology of the local
splitting data, \(\tilde B\) is the lifted upper triangular parabolic
(`kpParabolicTriple` of `BlockShape.singletons`), and \(\tilde N^-\) is the
range of `kpLowerSection`, the canonical splitting of the lower unipotent
group. For a lift \(g\) of a permutation matrix, `kpIntertwiningSubgroup`
\(U_g\) is the lifted upper radical meeting \(g\tilde N^-g^{-1}\). The
standard integral (`HasKPIntertwiningIntegral`) has scalar values
\[
  S_{If}(x)=\int_{U_g} S_f(g^{-1}ax)\,d\mu(a).
\]

## Test vectors near the identity of the big cell

- `BlockShape.eq_one_of_mem_oppositeUnipotentSubgroup_of_mem_parabolic`:
  the opposite block radical meets the upper block parabolic only in the
  identity. Entries strictly above the diagonal blocks vanish by
  oppositeness, entries strictly below them by parabolicity, and the
  diagonal blocks are the identity.
- `eq_one_of_mem_kpParabolic_of_mem_kpLowerSection`: the lifted upper
  triangular parabolic meets \(\tilde N^-\) only in the identity. The
  projection of an element of \(\tilde N^-\) is a lower unitriangular matrix.
  So an element in both groups projects to \(1\), and the section maps
  \(1\) to \(1\).
- `KPPrincipalSeriesCharacter.exists_lowerTestVector`: for every open set
  \(O\ni1\) of \(\tilde G\) there are a compact open subgroup \(K\subseteq O\),
  a vector \(f\) of the principal series and \(c\ne0\) such that, on
  \(\tilde N^-\), the scalar value \(S_f\) is \(c\) on \(K\) and \(0\) off
  \(K\).

  Proof. Translating a vector with a nonzero scalar value
  (`exists_scalarValue_ne_zero`, `scalarValue_action`) gives \(f_1\) with
  \(S_{f_1}(1)\ne0\). Let \(K_0\) be an open subgroup fixing \(S_{f_1}\) on
  the right (`scalarValue_exists_openSubgroup`). The Iwahori factorization
  `exists_kpPrincipalIwahoriSubgroup` gives a compact open subgroup
  \(K\subseteq O\cap K_0\) whose elements factor as
  \(k=p\,\ell\), with \(p\) in the lifted parabolic and \(\ell\in\tilde N^-\)
  lying in \(K\). The set \(\tilde BK\) is stable under left
  multiplication by the full covered Borel subgroup \(\tilde B\). The
  function equal to \(S_{f_1}\) on \(\tilde BK\) and to \(0\) elsewhere is
  therefore, like \(S_{f_1}\), left invariant under the lifted upper
  unipotent subgroup and covariant under the inducing maximal commutative
  subgroup \(\Omega\) by the inducing character times the half modulus;
  it is right invariant under \(K\cap K_0\). So it is the scalar value of
  a vector \(f\) (`exists_scalarValue_eq`). On \(K\) it equals
  \(S_{f_1}(1)\). An element \(v\in\tilde N^-\) lying in \(\tilde BK\) has
  the form \(v=p\,p'\ell\) with \(\ell\in K\cap\tilde N^-\). Then \(pp'\)
  lies in both the lifted parabolic and \(\tilde N^-\), so \(pp'=1\) and
  \(v=\ell\in K\).

## Convergent integrals

- `inv_mul_mul_mem_kpLowerSection_range`: for \(a\in U_g\), the conjugate
  \(g^{-1}ag\) lies in \(\tilde N^-\).
- `HasKPIntertwiningIntegral.ne_zero`: a convergent standard integral for
  a Haar measure is a nonzero operator. Take the test vector of
  `exists_lowerTestVector` for \(O=\tilde G\). The integrand at \(x=g\) is
  \(c\) times the indicator function of the open set
  \(A=\{a: g^{-1}ag\in K\}\), which contains \(1\). Integrability forces
  \(\mu(A)<\infty\), Haar measures give open nonempty sets positive measure,
  and the value \(S_{If}(g)=\mu(A)\,c\) is nonzero.

## Operators with cleared poles

`IsKPRegularizedIntertwinerAt` says that an operator \(J\) is the value at
the trivial unramified parameter \(z=1\) of a family
\(R(z)\) on the unramified twists. On the convergence chamber, the family
\(R(z)\) is the regularizing factor at \(z\) times the convergent standard
integral. Its scalar values are Laurent polynomials in \(z\).

- `kpUnramifiedMultiplier_eq_one_of_integral`: the Iwasawa multiplier of an
  unramified twist is \(1\) on the preimage of
  \(\mathrm{GL}_{s+1}(\mathcal O)\). The Iwasawa exponent of an integral
  matrix is \(0\) (`GeneralLinear.Iwasawa.exponent_eq`).
- `scalarValue_smul_intertwiner`: the scalar values of \(a\cdot I\) are
  \(a\) times those of \(I\).
- `kpUnramifiedIntertwinerAtOne_scalarValue`: the scalar values of the
  specialization `kpUnramifiedIntertwinerAtOne` are those of the family
  member at \(z=1\) applied to the section of the same vector.
- `IsKPRegularizedIntertwinerAt.scalarValue_eq_of_lower`: the value formula
  at points of the big cell. Let \(f\) be a test vector as above with
  constant \(c_0\), whose subgroup \(K\) lies over
  \(\mathrm{GL}_{s+1}(\mathcal O)\). Let \(y\) be a point such that
  \(g^{-1}by\in\tilde N^-\) for every \(b\in U_g\). Then
  \(\mu\{b: g^{-1}by\in K\}<\infty\) and
  \[
    S_{Jf}(y)=E_w(\chi)\cdot\mu\{b: g^{-1}by\in K\}\cdot c_0,
  \]
  where \(E_w(\chi)\) is `kpIntertwiningRegularizingFactor` at the root
  power characters of the original data.

  Proof. By `kpUnramifiedMultiplier_eq_one_of_integral`, the integrand of
  the twisted integral at \(y\) is \(c_0\) times the indicator function of
  \(\{b: g^{-1}by\in K\}\), whatever \(z\) is. On the convergence chamber,
  the value at \(y\) is therefore the regularizing polynomial
  `kpRegularizingPolynomial` evaluated at \(z\), times the measure of that
  set, times \(c_0\). Integrability gives finiteness of the measure. The
  Laurent polynomial of the family at \(f,y\) agrees with this multiple of
  the regularizing polynomial on the open nonempty chamber, hence everywhere
  (`finiteLaurent_eq_zero_of_eval_on_open`). Evaluating at \(z=1\) gives
  the formula.
- `IsKPRegularizedIntertwinerAt.ne_zero`: if the regularizing factor at the
  original data is nonzero and the measure is Haar, the operator is nonzero.
  Apply the value formula at \(y=g\) to the test vector for
  \(O\) the preimage of \(\mathrm{GL}_{s+1}(\mathcal O)\). The set
  \(\{b: g^{-1}bg\in K\}\) is open and contains \(1\).
- `HasKPIntertwiningIntegral.comp_regularized_ne_zero`: let
  \(\ell(w_1w_2)=\ell(w_1)+\ell(w_2)\), with lifts \(g_1,g_2\). Let \(J\) be
  an operator of \(w_2\) at \(R\) with cleared poles and nonzero
  regularizing factor, and \(I\) a convergent standard integral of \(w_1\)
  at \(R^{w_2}\), both for Haar measures. Then \(I\circ J\ne0\).

  Proof. Take the test vector \(f\) for \(R\) as in
  `IsKPRegularizedIntertwinerAt.ne_zero` and evaluate at
  \(x=g_1g_2\). For \(a\in U_{g_1}\) and \(b\in U_{g_2}\),
  \[
    g_2^{-1}b\,(g_1^{-1}ax)=x^{-1}(g_1bg_1^{-1}a)\,x ,
  \]
  and \(g_1bg_1^{-1}a\in U_{g_1g_2}\). This is `kpInversionLift_mul` in
  inversion coordinates, with `kpInversionLift_mem`. So every point
  \(y_a=g_1^{-1}ax\) satisfies the hypothesis of the value formula, and
  \[
    S_{I(Jf)}(x)=E_{w_2}(\chi_R)\,c_0\int_{U_{g_1}} m(a)\,d\mu_1(a),\qquad
    m(a)=\mu_2\{b: g_2^{-1}by_a\in K\}.
  \]
  The function \(m\) is nonnegative and integrable, since the integrand of
  \(I\) is integrable. It is positive on the open set
  \(\{a: x^{-1}ax\in K\}\ni1\), where the set defining \(m(a)\) is open,
  contains \(1\), and has finite measure. Hence
  \(\int m\,d\mu_1>0\) (`integral_pos_iff_support_of_nonneg`), and the
  value is nonzero.

## Source

Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§I.2, proof of Theorem I.2.9, p. 72 (PDF p. 39). The proof there opens
with the remark that the regularized operator \(I_w\) is nonzero. The
argument uses the right \(L\)-invariant vector supported on \(\tilde BL\)
for a small compact open subgroup \(L\), whose transform has a nonzero
value at \(w\). This module follows that remark. It takes the support
\(\tilde BK\) from an Iwahori factorization, and evaluates at points of
the big cell so that the integrand does not depend on the unramified
parameter. Laurent continuation then passes from the convergence chamber to
the regularized value. The composite statement is the form used later in
the same proof (\(I_{w}\circ I_{s}\ne0\) for \(\ell(ws)>\ell(w)\)).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
