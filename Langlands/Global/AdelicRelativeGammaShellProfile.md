# Relative split profiles of Levi quotient kernels

The module `Langlands.Global.AdelicRelativeGammaShellProfile` transports integrals over
the quotient \(\Gamma_R^1\backslash M_P(\mathbb A)^1\) to integrals over shell
coordinates: a lower norm-one fundamental domain, a projected compact group, the lower
radical and the relative split coordinates. It then computes the profile of the
fixed-displacement kernel in these coordinates.

Throughout, \(G\) is connected reductive over a number field \(F\) with a maximal split
torus, a generic cocharacter \(\nu\), relative root reflection data \(D\), a compact
subgroup \(K\) in good position for the minimal parabolic and a bijective real-linear
restriction \(X_F(P_0)\otimes\mathbb R\to X_F(T)\otimes\mathbb R\). Let \(R\subseteq P\)
be sets of simple roots and \(Q_R\le Q_P\). Inside \(M_P\) the intrinsic lower parabolic
indexed by \(R\) has Levi \(M_R^P\), unipotent radical \(N_R^P\) and positive split
component \(B_R^P\). Let \(K_P\) be the projection of \(K\) to \(M_P(\mathbb A)\)
(`projectedLeviCompact`), \(\Gamma_R^1\) the rational norm-one parabolic subgroup
`parabolicRationalNormOneSubgroup` and \(\mu_R\) the Haar quotient measure on
\(\Gamma_R^1\backslash M_P(\mathbb A)^1\). The shell base space is
\(Y=M_R^P(\mathbb A)^1\times K_P\) and the split coordinates are
\(x\in\mathbb R^{P\setminus R}\).

## Definitions

- `relativeGammaShellLeviMeasure`: Haar measure on \(M_R^P(\mathbb A)^1\) restricted to
  a fundamental domain of its rational points.
- `relativeGammaShellCompactMeasure`: the Haar probability on \(K_P\).
- `relativeGammaShellBaseMeasure`: the product of these two on \(Y\).
- `relativeGammaShellRadicalMeasure`: the normalized Haar measure of
  \(N_R^P(\mathbb A)\) restricted to a fundamental domain of its rational points.
- `relativeGammaShellSplitChart`: the measurable equivalence of
  \(\mathbb R^{P\setminus R}\) with \(B_R^P\) given by relative coroot coordinates.
- `relativeGammaShellSplitPoint` and `relativeGammaShellSplitDensity`: the image in
  \(G(\mathbb A)\) of the split point with coordinates \(x\), and the inverse modulus
  density of the lower parabolic there (`relativeSplitCoordinateDensity`).
- `relativeGammaShellBasePoint g y`: \(\iota_P(m)\,\iota_P(k_P)\,g\) for
  \(y=(m,k_P)\in Y\) and \(g\in K\).
- `relativeGammaShellKernelProfile hP hle ker (y, x)`: the split density at \(x\) times
  the radical integral \(\int\ker(n\,b_x\,m\,k_P)\,dn\) of a kernel on
  \(M_P(\mathbb A)^1\). Here the point is assembled by `shellGroupCoordinates` from
  \(n\), the split point \(b_x\), \(m\) and \(k_P\).

## Statements

`relativeGammaShellIntegration`. Let \(Q_R\le Q_P\), \(P\) simple, and \(d\Omega\) an
s-finite measure on a measurable space \(\Omega\). There is \(c>0\) with the following
property. Let \(\ker:\Omega\times M_P(\mathbb A)^1\to\mathbb C\) be left invariant under
\(\Gamma_R^1\) in the second variable, and let \((\xi,q)\mapsto\ker(\xi,m_q)\) be
integrable for \(d\Omega\otimes\mu_R\), with \(m_q\) the chosen representative. Then the
profile \(((\xi,y),x)\mapsto\) `relativeGammaShellKernelProfile` of \(\ker(\xi,\cdot)\)
at \((y,x)\) is integrable for \(d\Omega\otimes(\text{base measure})\otimes dx\), and
\[
  \int_{\Omega\times\Gamma_R^1\backslash M_P(\mathbb A)^1}\ker
    = c\int_{(\Omega\times Y)\times\mathbb R^{P\setminus R}}\text{profile}.
\]
The constant \(c\) depends only on the measures and the chart, not on \(\ker\).

`relativeGammaShellKernelProfile_one`. Let \(R\subseteq P\) with \(P\) simple, \(T\) and
\(X\) truncation parameters, and \(\varphi,\psi\) continuous and left invariant under
\(U_P(\mathbb A)M_P(F)\). For \(g\in K\) and \((y,x)\in Y\times\mathbb R^{P\setminus R}\),
the profile of the kernel `relativeLeviGammaTranslateKernel` \(R\), \(P\), \(T\),
\(\varphi\), \(\psi\), \(g\), \(1\), \(X\) is
\[
  \text{relativeGammaSplitProfile}(T,\varphi,\psi)(y_g,x)\cdot
    \Gamma_R'^P(v(x)-T,X),
\]
where \(y_g\) is `relativeGammaShellBasePoint` \(g\) \(y\), \(v\) is
`splitCoordinateVector R P` and \(\Gamma'\) is `gammaPrime`.

## Proof

For the integration formula, the lower parabolic of \(M_P\) has a coroot Iwasawa
measure (`relativeCorootIwasawaMeasure`). The characteristic shell coordinates
transport the product of radical, weighted split, Levi and compact measures to
\(\mu_R\) (`characteristicShellCoordinates`). After reordering the factors
(`measurePreserving_shellReorder`, `measurePreserving_prodAssoc`), the invariance of the
kernel identifies its quotient values with its values on the shell points
(`LeftCosetSpace.out_mk_of_invariant`). Fubini integrates out the radical first. Pulling
back the weighted split measure along the coordinate chart gives the split density and
the scalar \(c\) (a private lemma on densities under measure-preserving charts).

For the kernel profile, the base point has height in the coroot span of \(R\)
(`relativeCutoffLowerLeviHeight`). By `relativeSplitPoint_spec` the height of
\(b_xy_g\) is \(v(x)+H_0(y_g)\). Shifting by a vector of that span does not change the
cutoff \(\Gamma_R'^P\) (`relativeCutoffs_add_lowerCorootSubspace`). The radical average
of the kernel replaces \(\psi\) by its constant term along \(Q_R\)
(`integral_shellRadical_gammaTerm`).

## Provenance

The coordinates are those of the relative integration formula used for the cutoff in
the truncated period identity, [H. Jacquet, E. Lapid and J. Rogawski, *Periods of
automorphic forms*, J. Amer. Math. Soc. 12 (1999), §7, equation (26) and the
integration that follows it, pp. 194–195](https://www.math.columbia.edu/~hj/S0894-0347-99-00279-9.pdf#page=22).
