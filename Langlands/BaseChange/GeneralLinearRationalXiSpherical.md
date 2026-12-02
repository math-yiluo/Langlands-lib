# The spherical function `Ξ` of `GL_n(F)` in matrix coordinates

Let \(F\) be a nonarchimedean local field and \(X = \mathrm{GL}_n\) over \(F\) as a
group scheme, with its standard integral model, the diagonal torus and the upper
cocharacter `GL.upperCocharacter F n`. The Library defines Harish-Chandra's
function \(\Xi\) on the rational points, `rationalXi hK hI`, for a compact
subgroup \(K\) with \(G(F) = P_0(F)K\) (Waldspurger, *La formule de Plancherel pour
les groupes p-adiques*, 2003, II.1). This module transports its basic properties to
matrices through `rationalPointsContinuousMulEquiv n F`, written \(e\), for the
standard integral points \(K\) and the upper Borel subgroup \(P_0\). Write
\(\Xi(g) = \)`rationalXi hK hI (e.symm g)` and \(K_0 = \mathrm{GL}_n(\mathcal O)\)
(`integralRange`).

## Statements

- `symm_mem_standardIntegralPoints_iff`: \(e^{-1}(g) \in K\) if and only if
  \(g \in K_0\). `isOpen_standardIntegralPoints`: \(K\) is open.
- `generalLinearRationalXi_nonneg`, `continuous_generalLinearRationalXi`: \(\Xi\) is
  nonnegative and continuous.
- `generalLinearRationalXi_mul_mul`: \(\Xi(kgk') = \Xi(g)\) for \(k, k' \in K_0\).
- `generalLinearRationalXi_inv`: \(\Xi(g^{-1}) = \Xi(g)\).
- `setLIntegral_generalLinearRationalXi_mul_mul`: for every Haar measure \(\mu_G\),
  \(\int_{K_0}\Xi(xky)\,d\mu_G(k) = \mu_G(K_0)\,\Xi(x)\Xi(y)\) (Waldspurger,
  Lemma II.1.3).
- `exists_lintegral_generalLinearRationalXi_sq_lt_top`: for \(n > 0\) and every Haar
  measure there is \(d \in \mathbb N\) with
  \(\int_G \Xi(g)^2(1+\sigma(g))^{-d}\,d\mu_G < \infty\), where \(\sigma\) is
  `matrixHeight` (Waldspurger, Lemma II.1.5).

## The implemented proof

The equivalence \(e\) identifies \(K\) with \(K_0\)
(`mem_standardIntegralModel_integralPoints_iff`), so nonnegativity, continuity,
bi-invariance and inversion invariance come from `rationalXi_pos`,
`continuous_rationalXi`, `rationalXi_mul_mul` and `rationalXi_inv`, the last one
with `isConnectedReductive_generalLinear`, `isMaximalSplitTorus_diagonalTorus` and
`GL.upperCocharacter_generic`.

For the functional equation, push \(\mu_G\) forward to a Haar measure on the
rational points and restrict it to \(K\). On a compact open subgroup the
restriction of a Haar measure is \(\mu(K)\) times the pushforward of the normalized
Haar measure of \(K\) (`Analysis.restrict_eq_smul_map_normalizedHaar`). The
Library's `integral_rationalXi_mul_mul` gives the normalized integral as
\(\Xi(x)\Xi(y)\).

For square integrability, `rationalXiSquareIntegrable_of_upperBound` with the proved
upper bound `rationalXiUpperBound` applies to the identity matrix representation of
\(\mathrm{GL}_n\). Its Cartan and basis premises come from `generalLinearPacketCompact`.
The rational height of the identity representation is `matrixHeight` in matrix
coordinates (`rationalHeight_id_eq_matrixHeight`).
