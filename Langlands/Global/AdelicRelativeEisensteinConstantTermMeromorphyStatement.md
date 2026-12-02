# Constant terms of continued relative Eisenstein series

The module `Langlands.Global.AdelicRelativeEisensteinConstantTermMeromorphyStatement` states one
proposition, `RelativeEisensteinConstantTermMeromorphyStatement`. It proves nothing. The
proposition concerns a pointwise meromorphic continuation \(E(\mu)\) of a relative Eisenstein
series \(E^{P_J}_{P_L}(\psi,\mu)\) of a square-integrable form between nested standard
parabolics \(P_L\subseteq P_J\). Wherever \(E\) is holomorphic in \(\mu\), \(E(\mu)\) is a
continuous function on \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\). The constant terms of
\(E(\mu)\) along the standard parabolics \(P_R\subseteq P_J\) are meromorphic in \(\mu\), with
the same domain of holomorphy as \(E\).

## Data

The data are those of `RelativeEisensteinImaginaryContinuationStatement` (module
`Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationStatement`):

- A number field \(F\) and a group scheme \(G\) over \(F\) whose structure morphism is affine
  and locally of finite type and whose total space is affine.
- A standard parabolic family `fam` of \(G\) and two standard indices \(L\le J\), with standard
  parabolics \(P_L\subseteq P_J\), Levi subgroups \(M_L\), \(M_J\) and unipotent radicals
  \(U_L\), \(U_J\).
- `t : NestedLeviParabolic fam L J`: a parabolic subgroup of \(M_J\) whose pullback along the
  Levi projection \(P_J\to M_J\) is \(P_L\). It defines the relative cosets
  \(P_L(F)\backslash P_J(F)\).
- A subgroup \(K\) of \(G(\mathbb A)\) with the Iwasawa property for \(P_L\) (`hKL`) and for
  the minimal standard parabolic. \(K\) is a maximal compact subgroup of \(G(\mathbb A)\), and
  its inverse image in \(M_{L'}(\mathbb A)\) is a maximal compact subgroup for every standard
  index \(L'\).
- A matrix representation `rho` of \(G\) that is a closed embedding, and smoothness `hsmooth`
  of \(G\) of some relative dimension.
- A square-integrable induced form \(\psi\) on \(U_L(\mathbb A)M_L(F)\backslash G(\mathbb A)\)
  (`IsSquareIntegrableInducedForm` for \(K\), `rho`, `hsmooth` and the radical and Levi of
  \(P_L\)), that is, an element of \(\mathcal A^2_{P_L}\).
- A function \(E\) from the parameters \(\mu\in X^*(P_L)\otimes\mathbb C\) to functions on
  \(G(\mathbb A)\), and a set \(D\) of parameters.

## Hypotheses on \(E\)

For \(\mu\in X^*(P_L)\otimes\mathbb C\) write \(\psi_\mu(g)=\psi(g)\,e^{\langle\mu,
H_{P_L}(g)\rangle}\) (`hKL.parameterTwist ψ μ`) and
\[
  E^{P_J}_{P_L}(\psi,\mu)(g)=\sum_{\gamma\in P_L(F)\backslash P_J(F)}\psi_\mu(\gamma g)
\]
(`t.relativeEisensteinSeries`).

1. For every \(g\in G(\mathbb A)\) the function \(\mu\mapsto E(\mu)(g)\) is meromorphic in
   linear coordinates with domain of holomorphy \(D\) (`IsMeromorphicInCoordinatesOn`). In
   particular \(D\) is open and dense in coordinates.
2. There is a real number \(R\) such that, whenever the image of \(\mu\) under
   `intrinsicNestedParameterEquiv` (the parameter of the intrinsic parabolic \(P_L\cap M_J\) of
   \(M_J\)) is \(R\)-regular for the intrinsic root presentation of \(P_L\cap M_J\) in \(M_J\)
   (`ParabolicRootPresentation.IsRegularParameter`), the family
   \(\gamma\mapsto\psi_\mu(\gamma g)\) is summable at every \(g\)
   (`t.HasSummableRelativeSeries`) and \(E(\mu)=E^{P_J}_{P_L}(\psi,\mu)\).

The regularity condition is the one of `RelativeEisensteinImaginaryContinuationStatement`,
whose Markdown describes the intrinsic root presentation.

## Conclusion

1. For every \(\mu\in D\), the function \(E(\mu)\) is continuous on \(G(\mathbb A)\) and left
   invariant under \(U_J(\mathbb A)M_J(F)\) (`IsLeftInvariantUnder` for
   `parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J)`).
2. For every standard index \(R\le J\) and every \(g\in G(\mathbb A)\), the function
   \[
     \mu\longmapsto E(\mu)_R(g)=\int_{U_R(F)\backslash U_R(\mathbb A)}E(\mu)(u g)\,du
   \]
   (`fam.constantTerm R`) is meromorphic in linear coordinates with domain of holomorphy \(D\).

The domain \(D\) of the conclusion is the domain of the hypothesis: wherever \(E\) is
holomorphic in \(\mu\) at every point of \(G(\mathbb A)\), so are its constant terms. The
proposition says nothing about \(D\) beyond what the hypothesis gives; when \(D\) contains the
imaginary axis (as in `RelativeEisensteinImaginaryContinuationStatement`), the constant terms
are holomorphic there.

## Mathematical content

The following explains how the proposition follows from the sources. It is explanatory and
not proved here.

**Reduction to the Levi \(M_J\).** As in the Markdown of
`RelativeEisensteinImaginaryContinuationStatement`, the slices of the relative series along
\(U_J(\mathbb A)\,a_x\,M_J(\mathbb A)\,k\) are, up to an entire factor \(c_x(\mu)\), finite
combinations \(\sum_a c_a(k)\,E_{P_L\cap M_J}(v_a,\mu')\) of Eisenstein series of \(M_J\) for
the intrinsic parabolic \(P_L\cap M_J\), with square-integrable profiles \(v_a\), continuous
coefficients \(c_a\) on \(K\) and the linear equivalence \(\mu\mapsto\mu'\) of parameter
spaces (Delorme (4.1); the Library theorems
`StandardParabolicFamily.intrinsicRelativeEisensteinSeries` and
`StandardParabolicFamily.nestedLeviInducingProfiles`).

**Continuation with values in functions of uniform moderate growth.** By Bernstein–Lapid,
Theorem 2.3 (1), applied to \(M_J\), each \(E_{P_L\cap M_J}(v_a,\cdot)\) continues to a
meromorphic function \(\mathcal E_a\) with values in the space
\(\mathcal F_{\mathrm{umg}}\) of smooth functions of uniform moderate growth on
\(M_J(F)\backslash M_J(\mathbb A)\); wherever \(\mathcal E_a\) is regular, its value is moreover
an automorphic form. The space \(\mathcal F_{\mathrm{umg}}\) is defined in Bernstein–Lapid, §7.1
(pp. 210–211), as follows. Fix a Siegel domain \(\mathfrak S\) and a Weyl-invariant Euclidean norm
on \(\mathfrak a_0\). For \(R>0\) and an open subgroup \(K_f\) of the finite adelic points, let
\(\mathcal F^R_{\mathrm{sm},K_f}\) be the Fréchet space of smooth right \(K_f\)-invariant functions
\(f\) such that, for every \(X\) in the universal enveloping algebra of the archimedean Lie
algebra, the derivative \(\delta(X)f\), pulled back to \(\mathfrak S\), is bounded by a constant
multiple of \(e^{R\lVert H_0(\cdot)\rVert}\). The smooth part \(\mathcal F^R_{\mathrm{sm}}\) is the
union of these spaces over the levels \(K_f\), and \(\mathcal F_{\mathrm{umg}}\) is the union of the
\(\mathcal F^R_{\mathrm{sm}}\) over \(R>0\). This union is not a Fréchet space. The Corollary at the
end of §8.6 (p. 226) chooses a single stage: on every bounded open set of parameters,
\(\mathcal E_a\) is a meromorphic function, with singularities along finitely many root
hyperplanes, into one space \(\mathcal F^R_{\mathrm{sm}}\). Its values are right invariant under the
level of the inducing data, so they lie in one Fréchet space \(\mathcal F^R_{\mathrm{sm},K_f}\). On
this space, evaluation at a point and the supremum over a compact set are continuous seminorms.
Meromorphy is meant in the sense of §3.1 (p. 192): near every point there are holomorphic
\(q\not\equiv0\) and \(h\) with \(q\,\mathcal E_a=h\) on the holomorphy set, not on the whole
neighborhood.

Combining the finitely many profiles with the slice identity gives the following. Let
\(\mathcal E(\mu)\) be the resulting continuation of \(E^{P_J}_{P_L}(\psi,\mu)\), and let \(D'\) be
its open dense set of holomorphy. Near every parameter \(\mu_0\) there are three objects:

- a connected open neighborhood \(W\);
- a holomorphic scalar \(q\not\equiv0\) on \(W\);
- a function \(H\) on \(W\times G(\mathbb A)\) that is jointly continuous, holomorphic in \(\mu\),
  and left invariant under \(U_J(\mathbb A)M_J(F)\) in \(g\).

They satisfy \(H(\mu,\cdot)=q(\mu)\,\mathcal E(\mu)\) for \(\mu\in W\cap D'\). The numerator
\(H\) is defined on all of \(W\). It need not equal \(q\) times any value of the given \(E\) off
\(D\), because the proposition allows \(E\) to take arbitrary values outside \(D\).

**Comparison with the given \(E\).** Fix \(g\). Both \(\mu\mapsto E(\mu)(g)\) (hypothesis 1) and
\(\mu\mapsto\mathcal E(\mu)(g)\) are meromorphic. By hypothesis 2 they agree on the regular
region, which is open and nonempty. The parameter space is connected, so the identity theorem
for meromorphic functions makes them agree on \(D\cap D'\). Hence
\(H(\mu,g)=q(\mu)\,E(\mu)(g)\) for \(\mu\in W\cap D\cap D'\). Both sides are holomorphic in
\(\mu\) on \(W\cap D\), and \(D'\) is dense, so this identity holds on all of \(W\cap D\).

**Holomorphic points.** Let \(\mu_0\in D\), with \(W\), \(q\) and \(H\) as above. If the parameter
space \(X^*(P_L)\otimes\mathbb C\) is zero (this happens, for example, when \(G\) is the norm-one
torus of a quadratic extension and \(P_L=P_J=G\)), then \(W=\{\mu_0\}\), and \(q\not\equiv0\)
means \(q(\mu_0)\ne0\). So \(E(\mu_0)=H(\mu_0,\cdot)/q(\mu_0)\), which is continuous and left
invariant under \(U_J(\mathbb A)M_J(F)\). Otherwise the parameter space has positive dimension.
Choose linear coordinates \(\mu=\mu_0+z e_1+w\) such that \(z\mapsto q(\mu_0+z e_1)\) does not
vanish identically. Then choose \(r>0\) and a neighborhood \(V\) of \(0\) in the remaining
coordinates with two properties. First, the closed polydisc \(\{|z|\le r\}\times V\) lies in
\(W\cap D\). Second, \(q\) has no zero on \(\{|z|=r\}\times V\). For \(|z|<r\) and \(w\in V\), the
function \(\zeta\mapsto E(\mu_0+\zeta e_1+w)(g)\) is holomorphic on the closed disc, and on the
circle it equals \(H/q\). The Cauchy integral formula gives
\[
  E(\mu_0+z e_1+w)(g)=\frac1{2\pi i}\oint_{|\zeta|=r}
  \frac{H(\mu_0+\zeta e_1+w,g)}{q(\mu_0+\zeta e_1+w)\,(\zeta-z)}\,d\zeta .
\]
The right side is jointly continuous in \((z,w,g)\). So \((\mu,g)\mapsto E(\mu)(g)\) is jointly
continuous near \(\{\mu_0\}\times G(\mathbb A)\), and in particular \(E(\mu_0)\) is continuous.
The same formula shows that \(E(\mu_0)\) is left invariant under \(U_J(\mathbb A)M_J(F)\),
because \(H(\mu,\cdot)\) is left invariant for every \(\mu\in W\).

**Constant terms.** Let \(R\le J\). Then \(U_R(F)\subseteq P_J(F)\subseteq U_J(\mathbb A)M_J(F)\),
and the quotient \(U_R(F)\backslash U_R(\mathbb A)\) is compact. For \(\mu\in W\) put
\[
  C(\mu,g)=\int_{U_R(F)\backslash U_R(\mathbb A)}H(\mu,u g)\,du .
\]
The integrand is jointly continuous and holomorphic in \(\mu\), and the domain of integration is
compact, so \(C(\cdot,g)\) is holomorphic on all of \(W\). For \(\mu\in W\cap D\) the identity
\(H(\mu,\cdot)=q(\mu)E(\mu)\) gives \(C(\mu,g)=q(\mu)\,E(\mu)_R(g)\). So \(q\) and \(C(\cdot,g)\)
are a local denominator and numerator for \(\mu\mapsto E(\mu)_R(g)\), with the identity required
on \(W\cap D\) only, as `IsMeromorphicInCoordinatesOn` asks. Holomorphy of
\(\mu\mapsto E(\mu)_R(g)\) on \(D\) follows in the same way from the joint continuity of \(E\) near
each \(\{\mu_0\}\times G(\mathbb A)\) with \(\mu_0\in D\): it is an integral, over a compact
space, of a jointly continuous integrand that is holomorphic in \(\mu\). When the parameter
space is zero, every function of \(\mu\) is holomorphic, and the identity
\(C(\mu_0,g)=q(\mu_0)\,E(\mu_0)_R(g)\) at the single parameter is all that is required.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, Journal
  of the American Mathematical Society 37 (2024), 187–234. Theorem 2.3 (1) (p. 191): meromorphic
  continuation of Eisenstein series induced from automorphic forms, with values in the smooth
  functions of uniform moderate growth, and automorphy of the values at regular parameters;
  here it is applied to the group \(M_J\) and its parabolic \(P_L\cap M_J\). §3.1 (p. 192):
  meromorphic functions into locally convex spaces, with the numerator identity on the
  holomorphy set. §7.1 (pp. 210–211): the spaces \(\mathcal F^R_{\mathrm{sm}}\) whose union is
  the space of smooth functions of uniform moderate growth. The Corollary at the end of §8.6
  (p. 226): meromorphy into a single space \(\mathcal F^R_{\mathrm{sm}}\) on every bounded open
  set of parameters. [Bernstein–Lapid](https://doi.org/10.1090/jams/1020)
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in
  *On Certain L-Functions*, Clay Mathematics Proceedings 13, American Mathematical Society
  (2011), pp. 309–331, p. 322. The formula preceding (12) computes the constant term along
  \(R\subseteq Q\) of each relative summand \(E^Q_{Q_w}\) of the main part (12) through the
  fibers of the map \(\iota_{Q,R}\), and (13) is the inclusion of the exponents of the remainder,
  which Lapid continues analytically ("By analytic continuation (13) continues to hold whenever
  \(E_P(\cdot,\varphi,\lambda)\) and \(M(w,\lambda)\varphi\) are regular"). Continuing this
  inclusion uses the meromorphy in the parameter of the constant terms of the relative summands,
  which is what the proposition states.
- P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
  109107, (3.5) and (4.1): the relative Eisenstein series \(E^Q_P\) characterized by its slices,
  which are Eisenstein series of \(M_Q\).
