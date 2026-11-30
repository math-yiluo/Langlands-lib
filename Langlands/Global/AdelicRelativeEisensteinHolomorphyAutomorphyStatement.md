# Automorphy of continued relative Eisenstein series at holomorphic points

The module `Langlands.Global.AdelicRelativeEisensteinHolomorphyAutomorphyStatement` states one
proposition, `RelativeEisensteinHolomorphyAutomorphyStatement`. It proves nothing. It concerns
the relative Eisenstein series of an automorphic form between nested standard parabolics
\(P_L\subseteq P_J\). Take any function of the parameter that is pointwise meromorphic and agrees
with the series where the series converges. At every point of its domain of holomorphy its value
is automorphic on \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\). This is Theorem 2.3 (1) of
Bernstein–Lapid (2024), "whenever regular, \(E(\varphi,\lambda)\in\mathcal A_G\)", applied to
the Levi \(M_J\) and its parabolic \(P_L\cap M_J\).

The module `Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationReduction` uses the
proposition as a premise.

## Data

The data are those of `RelativeEisensteinImaginaryContinuationStatement` (module
`Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationStatement`). Only the hypothesis on
\(\psi\) is weaker: \(\psi\) is automorphic, not square integrable.

- A number field \(F\) and a group scheme \(G\) over \(F\) whose structure morphism is affine
  and locally of finite type and whose total space is affine.
- A standard parabolic family `fam` of \(G\) and two standard indices \(L\le J\), with standard
  parabolics \(P_L\subseteq P_J\), Levi subgroups \(M_L\), \(M_J\) and unipotent radicals
  \(U_L\), \(U_J\).
- `t : NestedLeviParabolic fam L J`: a parabolic subgroup of \(M_J\) whose pullback along the
  Levi projection \(P_J\to M_J\) is \(P_L\). It defines the relative cosets
  `t.RelativeCosets`, which are the cosets \(P_L(F)\backslash P_J(F)\) of rational points.
- A subgroup \(K\) of \(G(\mathbb A)\) with the Iwasawa property for \(P_L\) (`hKL`) and for
  the minimal standard parabolic. \(K\) is a maximal compact subgroup of \(G(\mathbb A)\), and
  its inverse image in \(M_{L'}(\mathbb A)\) is a maximal compact subgroup for every standard
  index \(L'\). Good position with respect to a minimal Levi subgroup is not assumed.
- A matrix representation `rho` of \(G\) that is a closed embedding (`IsClosedSubgroup rho`), and
  smoothness `hsmooth` of \(G\) of some relative dimension. Together they define automorphic
  forms on \(G\).
- A function \(\psi\) on \(G(\mathbb A)\) that is automorphic on
  \(U_L(\mathbb A)M_L(F)\backslash G(\mathbb A)\) for \(K_\infty=K\cap G(\mathbb A_\infty)\) and
  `rho` (`fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho L ψ`). This
  means: left invariant under \(U_L(\mathbb A)M_L(F)\), smooth, \(K_\infty\)-finite, finite
  under the centre of the enveloping algebra, and of moderate growth. In the notation of
  Mœglin–Waldspurger I.2.17, \(\psi\in\mathcal A(U_L(\mathbb A)M_L(F)\backslash G(\mathbb A))\).

## Hypotheses on the continuation

For \(\mu\in X^*(P_L)\otimes\mathbb C\) write \(\psi_\mu(g)=\psi(g)\,e^{\langle\mu,
H_{P_L}(g)\rangle}\) (`hKL.parameterTwist ψ μ`), with the Iwasawa height \(H_{P_L}\) of \(K\),
and
\[
  E^{P_J}_{P_L}(\psi,\mu)(g)=\sum_{\gamma\in P_L(F)\backslash P_J(F)}\psi_\mu(\gamma g)
\]
(`t.relativeEisensteinSeries`, the unconditional sum of a family indexed by
`t.RelativeCosets`; it is \(0\) by convention where the family is not summable).

The proposition is then quantified over a function \(E\) from \(X^*(P_L)\otimes\mathbb C\) to
functions on \(G(\mathbb A)\) and a set \(D\) of parameters such that:

1. for every \(g\in G(\mathbb A)\), the function \(\mu\mapsto E(\mu)(g)\) is meromorphic in
   linear coordinates with domain of holomorphy \(D\) (`IsMeromorphicInCoordinatesOn`). So \(D\)
   is open and dense, \(\mu\mapsto E(\mu)(g)\) is holomorphic on \(D\), and near every point of
   the parameter space it is a quotient of holomorphic functions;
2. there is a real number \(R\) such that \(E(\mu)=E^{P_J}_{P_L}(\psi,\mu)\) for every \(\mu\)
   whose image under `intrinsicNestedParameterEquiv` is \(R\)-regular. Regularity is that of
   `RelativeEisensteinImaginaryContinuationStatement`: it is
   `ParabolicRootPresentation.IsRegularParameter` for the intrinsic root presentation of
   \(P_L\cap M_J\) in \(M_J\), given by the intrinsic standard family
   `fam.intrinsicStandardFamily J` at the index `fam.intrinsicStandardIndex J L hLJ`, with the
   split component of that index and the maximal split torus of `fam`.

## Conclusion

For every \(\mu\in D\), \(E(\mu)\) is automorphic on
\(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\) for \(K_\infty\) and `rho`
(`fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J (E μ)`).

## Remarks on the formulation

- \(R\)-regularity becomes stronger as \(R\) grows. So hypothesis 2 for one \(R\) implies it for
  every larger \(R\). Only its consequence for large \(R\) matters: \(E\) agrees with the series
  on a nonempty open region where the series converges.
- For small \(R\), hypothesis 2 also covers parameters where the series diverges and the sum is
  \(0\) by convention. Then it may fail for every meromorphic \(E\), and the proposition holds
  vacuously for that \(R\). It never asks for more than the mathematical content below provides.
- The proposition does not say that \(E\) exists, and it does not locate \(D\). Under the
  hypotheses, \(E\) and \(D\) are determined by \(\psi\) up to shrinking \(D\): by the identity
  theorem, \(\mu\mapsto E(\mu)(g)\) is the continuation of the series.

## Mathematical content

The following explains the mathematical origin of the proposition. It is explanatory and not
proved here.

**Reduction to the Levi \(M_J\).** The map
\(P_L(F)\backslash P_J(F)\to(P_L\cap M_J)(F)\backslash M_J(F)\) is a bijection. The relative
series is left invariant under \(U_J(\mathbb A)\), and \(K\) has the Iwasawa property for
\(P_J\) (it has it for the minimal standard parabolic). For \(k\in K\) let \(\psi^k\) be the
normalized slice \(m\mapsto\delta_{P_J}^{-1/2}(m)\,\psi(mk)\) on \(M_J(\mathbb A)\)
(`normalizedLeviValue`; `normalizedRelativeLeviSlice` at the origin of the split coordinates).
Its parameter twists are those of \(\psi\), read through the linear equivalence
\(\mu\mapsto\mu'\) (`intrinsicNestedParameterEquiv`). The Library theorem
`StandardParabolicFamily.intrinsicRelativeEisensteinSeries` (module
`Langlands.Global.AdelicIntrinsicRelativeEisensteinSeries`) gives
\[
  \bigl(E^{P_J}_{P_L}(\psi,\mu)\bigr)^k=E_{P_L\cap M_J}(\psi^k,\mu'),
\]
where \(E_{P_L\cap M_J}\) is the Eisenstein series of \(M_J\) for its parabolic
\(P_L\cap M_J\), built with the compact \(K_M\), the inverse image of \(K\) in
\(M_J(\mathbb A)\). The slice \(\psi^k\) is an automorphic form on
\((U_L\cap M_J)(\mathbb A)M_L(F)\backslash M_J(\mathbb A)\). Mœglin–Waldspurger I.2.17 shows this.
A function on \(U(\mathbb A)M(F)\backslash G(\mathbb A)\) is automorphic if and only if it is
smooth and \(K\)-finite and its slices on \(M\) are automorphic. Apply this to \(P_L\) in \(G\)
and to \(P_L\cap M_J\) in \(M_J\). The slices of \(\psi^k\) on \(M_L\) are slices of \(\psi\).

**Convergence.** By Godement's criterion for \(M_J\) (Mœglin–Waldspurger II.1.5), the series
\(E_{P_L\cap M_J}(\psi^k,\mu')\) converges for \(\mu'\) sufficiently regular in the chamber of
\(P_L\cap M_J\), read in its intrinsic root presentation. Hypothesis 2 therefore makes \(E\) agree
with the convergent series on a nonempty open set of parameters.

**The continuation of Bernstein–Lapid on \(M_J\).** Theorem 2.3 of Bernstein–Lapid, for the group
\(M_J\), the parabolic \(P_L\cap M_J\) and the automorphic form \(\psi^k\), gives three facts:

- (1) \(\mu'\mapsto E_{P_L\cap M_J}(\psi^k,\mu')\) extends to a meromorphic function with values in
  the space of smooth functions of uniform moderate growth on \(M_J(F)\backslash M_J(\mathbb A)\);
- (1) at every point where this function is regular, its value is an automorphic form;
- (6) its singularities lie along root hyperplanes.

Meromorphy here is the vector-valued notion of Bernstein–Lapid §3.1, of which
`IsMeromorphicOn` is the Library's version.

**Identification with \(E\).** Fix \(k\) and \(m\in M_J(\mathbb A)\). Two functions of \(\mu\)
are meromorphic on the connected parameter space: \(\mu\mapsto E(\mu)(mk)\), by hypothesis 1, and
\(\mu\mapsto\delta_{P_J}^{1/2}(m)\,E_{P_L\cap M_J}(\psi^k,\mu')(m)\), since point evaluations
are continuous. They agree on the nonempty open set where the series converge, so they agree
wherever both are holomorphic. Now let \(\mu_0\in D\). Near \(\mu_0'\), Theorem 2.3 (6) writes the
vector-valued continuation as \(h(\mu')/p(\mu')\). Here \(p\) is a product of affine linear forms
defining root hyperplanes through \(\mu_0'\), and \(h\) is holomorphic. For each \(m\),
\(h(\mu')(m)/p(\mu')\) agrees with the function \(E(\mu)(mk)\), up to the factor
\(\delta_{P_J}^{1/2}(m)\), and that function is holomorphic at \(\mu_0\). So \(h(\cdot)(m)\)
vanishes on each of these hyperplanes, for every \(m\). Point evaluations separate functions, so
\(h\) vanishes on them. A holomorphic vector-valued function that vanishes on a hyperplane is
divisible by its linear form. Dividing one factor at a time, the vector-valued continuation is
regular at \(\mu_0'\), and its value there is the slice of \(E(\mu_0)\) at \(k\). By Theorem 2.3
(1), every slice of \(E(\mu_0)\) is an automorphic form on \(M_J(F)\backslash M_J(\mathbb A)\).

**Reassembly on \(G\).** Right translation by \(k\in K\) commutes with the relative series, since
\(H_{P_L}\) is right \(K\)-invariant. The right \(K\)-translates of \(\psi\) span a
finite-dimensional space; choose a basis \(\psi_1,\dots,\psi_r\) of right translates
\(\psi_i=\psi(\cdot\,k_i)\). By the identity theorem, the continuation of the series of every
right translate of \(\psi\) is a linear combination of the continuations
\(E(\cdot)(\cdot\,k_i)\), and these are holomorphic on \(D\). So the right \(K\)-translates of
\(E(\mu_0)\) span a finite-dimensional space. Smoothness of \(E(\mu_0)\) follows from this
finiteness and the smoothness of its slices, through the Iwasawa decomposition. The criterion of
Mœglin–Waldspurger I.2.17, for \(P_J\) in \(G\), then shows that \(E(\mu_0)\) is automorphic on
\(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\).

**The compact subgroup.** Bernstein–Lapid (§2.1, p. 190) and Mœglin–Waldspurger (I.1.4) fix a
maximal compact subgroup in good position with respect to a minimal Levi subgroup. The proposition
allows any \(K\) with the stated Iwasawa and maximality properties. Its inverse image \(K_M\) in
\(M_J(\mathbb A)\) need not be in good position; the Markdown of
`RelativeEisensteinImaginaryContinuationStatement` gives an example. The bridge is the change of
compact subgroup described in the Markdown of `EisensteinAbsoluteConvergenceStatement` (module
`Langlands.Global.AdelicEisensteinConvergenceStatement`). Take \(K_0\) in good position for
\(M_J\) with \(K_{M,\infty}=nK_{0,\infty}n^{-1}\). Then an Eisenstein series of \(M_J\) for
\(K_M\) is a finite sum \(\sum_j e^{\langle\lambda,c_j\rangle}E^{K_0}(\varphi_j,\lambda)(\cdot\,n)\)
with coefficients entire in \(\lambda\). Each \(\varphi_j\) is the product of
\(\varphi(\cdot\,n^{-1})\) with the indicator of a left \(P(\mathbb A_f)\)-invariant open and
closed set, and is again automorphic for \(K_0\). Meromorphy, the location of the singularities
along root hyperplanes and automorphy at regular points therefore pass from \(K_0\) to \(K_M\).
Right translation by \(n\) turns \(K_{0,\infty}\)-finiteness into \(K_{M,\infty}\)-finiteness. The
quantified hypotheses are kept as stated. This change of compact is part of the derivation of the
proposition from the cited sources, not a hypothesis of it.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, Journal of
  the American Mathematical Society 37 (2024), 187–234. Theorem 2.3 (p. 191): (1) the Eisenstein
  series \(E(\varphi,\lambda)\) of \(\varphi\in\mathcal A_P\) extends to a meromorphic function
  with values in the smooth functions of uniform moderate growth, and "whenever regular,
  \(E(\varphi,\lambda)\in\mathcal A_G\)"; (6) its singularities are along root hyperplanes.
  §2.1 (p. 190): the maximal compact subgroup in good position. §3.1 (p. 192): holomorphic and
  meromorphic functions with values in locally convex spaces. Here the theorem is applied to the
  group \(M_J\) and its parabolic \(P_L\cap M_J\).
  [Bernstein–Lapid](https://doi.org/10.1090/jams/1020)
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press (1995). I.2.17 (pp. 37–38): automorphic forms on
  \(U(\mathbb A)M(F)\backslash G\), and the criterion that such a function is automorphic if and
  only if it is smooth, \(K\)-finite and all its slices \(\varphi_k\) on \(M\) are automorphic.
  II.1.5 (pp. 85–87): convergence of Eisenstein series of automorphic forms on a translate of the
  positive chamber (Godement's criterion). I.1.4: the maximal compact subgroup in good position.
  [Mœglin–Waldspurger](https://doi.org/10.1017/CBO9780511470905)
