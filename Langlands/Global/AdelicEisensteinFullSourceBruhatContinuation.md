# Continuation of the full-source Bruhat summands

`eisensteinFullSourceBruhatContinuation` proves `EisensteinFullSourceBruhatContinuationStatement`
from `Langlands.Global.AdelicEisensteinWeakBruhatReduction`. With the hypotheses of that
statement, every minimal Weyl representative \(w\) with full source intersection
\(P_w=P_I\) has a continued relative Eisenstein summand `term w`. For each adelic point \(g\)
the continuation is meromorphic in the parameter in coordinates, with a single domain of
holomorphy \(D\) for all \(w\) and \(g\) containing the whole imaginary axis. The functions
agree with `b.summand` on a common regular region. At each imaginary parameter they are
automorphic on \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\), with the compact subgroup
\(K_\infty=K\cap G(\mathbb A_\infty)\) and representation `rho` of the statement.

## Proof

The Lean proof applies `fullSourceBruhatContinuationReduction` to two theorems.

- `intertwiningSquareIntegrableExpansion` in `LocalWavePacketMainTermLimitProof` expresses the
  intertwined section on a regular region as a finite combination of fixed square-integrable
  induced forms with meromorphic coefficients that are holomorphic along the imaginary axis.
- `relativeEisensteinImaginaryContinuation` in `AdelicRelativeEisensteinImaginaryContinuationProof`
  continues the relative series for each of those forms. It supplies agreement with an
  absolutely summable series on an intrinsic regular region and automorphy at imaginary
  parameters.

For each \(w\), the reduction writes the continuation as
\[
  \operatorname{term}_w(\lambda,g)=\sum_i c_i(\lambda)E_i(e_w\lambda,g).
\]
Here \(c_i\) is an intertwining coefficient, \(E_i\) is the continued relative Eisenstein
series of the corresponding induced form, and \(e_w\) is transport of parameters by \(w\).
The domain for \(w\) is \(\bigcap_i(D_c\cap e_w^{-1}(D_i))\), where \(D_c\) is the common
coefficient domain and \(D_i\) is the domain of \(E_i\). It contains the imaginary axis because
\(e_w\) sends imaginary parameters to imaginary parameters. Transfer of regularity to the
intrinsic relative-series chambers justifies agreement with `b.summand` by linearity of the
absolutely summable series. At an imaginary parameter the finite combination is automorphic
by closure of `automorphicSubmodule` under scalar multiplication and addition.

The reduction intersects the domains over the finitely many full-source indices and takes
an upper bound for their regularity radii. These give the common domain and the common
region of agreement required by the statement.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  in *On Certain L-Functions*, Clay Mathematics Proceedings 13, American Mathematical
  Society (2011), pp. 309–331. Proposition 4 and (12) identify the full-source summands.
  Section 2 gives the intertwining results used for their finite expansions, and Proposition 6
  gives holomorphy on the imaginary axis for square-integrable inducing data.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  Journal of the American Mathematical Society 37 (2024), pp. 187–234, Theorem 2.3.
  The relative continuation uses continuation and automorphy of regular values on the Levi.
  [Bernstein–Lapid](https://doi.org/10.1090/jams/1020)
