# Proof of meromorphy for constant terms of continued relative Eisenstein series

The module `Langlands.Global.AdelicRelativeEisensteinConstantTermMeromorphyProof` proves
`RelativeEisensteinConstantTermMeromorphyStatement` as
`relativeEisensteinConstantTermMeromorphy`. It reduces continuity, left invariance and
constant-term meromorphy to properties of the normalized slices on the Levi \(M_J\).

## Normalized slices and the intrinsic presentation

Write \(\mu'\) for `fam.intrinsicNestedParameterEquiv hLJ μ`, the parameter of \(P_L\cap M_J\)
corresponding to \(\mu\), and \(D'\) for the image of \(D\) under this linear equivalence.
For \(m\in M_J(\mathbb A)\) write
\(\delta(m)^{-1/2}\) for `parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J))` at the
image of \(m\) in \(P_J(\mathbb A)\). Write \(f^k(m)=\delta(m)^{-1/2}f(mk)\) for the normalized
slice of \(f\) through \(k\in G(\mathbb A)\) (`normalizedLeviValue`). This is the normalized
restriction of Delorme (3.5).

The Iwasawa property for the minimal standard parabolic gives it for \(P_J\) by
`StandardParabolicFamily.isIwasawaCompact_of_bot`. The inverse image \(K_M\) of \(K\) in
\(M_J(\mathbb A)\) is maximal compact by hypothesis and has the Iwasawa property for
`t.intrinsicPresentation hLJ` by `intrinsicPresentation_isIwasawaCompact`. The inclusion
of \(P_L\) through \(P_J\) gives the same parameter twist \(\psi_\mu\) as `fam.p L`, and
restriction along `t'.ambientParabolicHom` takes \(\mu\) to \(\mu'\).

For each \(k\in K\), `NestedLeviParabolic.normalizedNestedLeviAutomorphy` gives automorphy of
\(\psi^k\) on the quotient of \(M_J(\mathbb A)\) by the adelic unipotent radical and the
rational Levi points of \(P_L\cap M_J\). This uses the automorphy conjunct of square
integrability. The absolute convergence theorem `eisensteinAbsoluteConvergence` gives a
summability threshold for the Eisenstein series of each \(\psi^k\).

Define \(\Phi_k(\nu)=E(\mu)^k\) with \(\nu=\mu'\). For fixed \(m\), transporting the parameter
and multiplying by \(\delta(m)^{-1/2}\) make \(\nu\mapsto\Phi_k(\nu)(m)\) meromorphic in
coordinates with domain of holomorphy \(D'\). Let \(R_0\) be the regularity threshold in the
hypothesis on \(E\).
For \(R_0\)-regular \(\nu\), the hypothesis identifies \(E(\mu)\) with the relative series and
`NestedLeviParabolic.relativeEisensteinLeviComparison` identifies \(\Phi_k(\nu)\) with the
Eisenstein series of \(\psi^k\) on \(M_J\) for \(K_M\). This gives Delorme (4.1) on the
regular region in the Library's parameter coordinates.

## Continuity and left invariance on \(D\)

The private lemma `eq_of_eq_of_mem_chartOpen` uses
`IsMeromorphicInCoordinatesOn.eqOn_of_eqOn_open` in a linear chart to transfer equalities
from the regular regions to the common domain of holomorphy. The regular regions are open
and nonempty in each chart by `isOpen_regularParameter_inCoordinates` and
`nonempty_regularParameter_inCoordinates`.

1. For a relative coset representative \(\gamma\in P_J(F)\) and \(u\in U_J(\mathbb A)\),
   `ParabolicSliceAutomorphy.exists_map_mul_radical_eq` writes \(\gamma u=v\gamma\) with
   \(v\in U_J(\mathbb A)\subseteq U_L(\mathbb A)\). Invariance of the parameter twist under
   \(U_L(\mathbb A)\) gives \(\psi_\mu(\gamma ug)=\psi_\mu(\gamma g)\) in
   `parameterTwist_rational_radical_mul`. The identity theorem makes \(E(\mu)\) left
   \(U_J(\mathbb A)\)-invariant on \(D\) from equality of the terms on the regular region.
2. `normalizedLeviSliceBasis` expands \(\psi^k\) as \(\sum_i c_i(k)\psi^{k_i}\) for a fixed
   finite family \(k_i\in K\), with each \(c_i\) continuous on \(K\). Choose a common threshold
   at least \(R_0\) and at least the summability thresholds for the finitely many slices
   \(\psi^{k_i}\). On that regular region `IsIwasawaCompact.eisensteinSeries_sum_mul` gives
   \(\Phi_k(\nu)=\sum_i c_i(k)\Phi_{k_i}(\nu)\). At fixed \(m\) the right side is meromorphic
   with domain of holomorphy \(D'\) by `IsMeromorphicInCoordinatesOn.sum`. The identity
   theorem extends the equality at every \(m\) to all \(\nu\in D'\).
3. If the matrix size \(N\) is zero, `subsingleton_adelicGroupPoints_of_rank_zero` gives
   continuity and invariance because \(G(\mathbb A)\) is a singleton. For \(N>0\),
   `eisensteinHolomorphyAutomorphy` and `eisensteinMeromorphicContinuation` applied on
   \(M_J\) make every \(\Phi_k(\mu')\) automorphic for \(\mu\in D\). In particular the
   slices are continuous and left \(M_J(F)\)-invariant. To prove left invariance of \(E(\mu)\)
   under \(M_J(F)\), write \(g=umk\) using `ParabolicSliceAutomorphy.exists_radical_levi_compact`,
   conjugate \(u\) past the rational Levi point, and use left \(U_J(\mathbb A)\)-invariance
   and \(\delta(y)=1\) for \(y\in M_J(F)\). Together the two invariances give invariance
   under \(U_J(\mathbb A)M_J(F)\) in `isLeftInvariantUnder_parabolicQuotient_of_slices`.
4. The multiplication map \(P_J(\mathbb A)\times K\to G(\mathbb A)\) is continuous,
   surjective and closed (`IsIwasawaCompact.isClosedMap_mul`), hence a quotient map.
   `ParabolicSliceAutomorphy.exists_map_eq_radical_mul_leviProjection` decomposes \(q\) into
   its radical part and Levi projection \(m(q)\). The pullback of \(E(\mu)\) to the
   product is
   \[
     (q,k)\longmapsto
     \delta(m(q))^{1/2}\sum_i c_i(k)\Phi_{k_i}(\mu')(m(q)).
   \]
   The Levi projection, inverse weight, coefficients and slices in this expression are
   continuous. The private lemma `continuous_of_slices` descends continuity along the
   quotient map.

## Constant terms

Let \(R\le J\), let \(R'\) be the intrinsic index of \(P_R\cap M_J\), and write
\(g=um_0\kappa\) with \(\kappa\in K\). For \(\mu\in D\),
`StandardParabolicFamily.constantTerm_normalizedLeviSlice` at \(k=g\) and \(m=1\) gives
\(E(\mu)_R(g)=(E(\mu)^g)_{R'}(1)\), using continuity and left invariance from the first
conclusion and \(\delta(1)=1\). For \(x\in M_J(\mathbb A)\),
`ParabolicSliceAutomorphy.exists_levi_mul_radical_eq` and left radical invariance give
\(E(\mu)(xg)=E(\mu)(xm_0\kappa)\). Multiplicativity of the normalizing factor shows that
\(E(\mu)^g(x)=\delta(m_0)^{1/2}\Phi_\kappa(\mu')(xm_0)\). Integrating this identity and
pulling the scalar outside the integral gives
\[
  E(\mu)_R(g)=\delta(m_0)^{1/2}\bigl(\Phi_\kappa(\mu')\bigr)_{R'}(m_0).
\]

`StandardParabolicFamily.compactSpace_radicalRationalQuotient` for the intrinsic family
gives compactness of \(U_{R'}(F)\backslash U_{R'}(\mathbb A)\).
`UnitaryExponent.isMeromorphicInCoordinatesOn_subgroupConstantTerm_of_frechet` then gives
meromorphy in coordinates with domain of holomorphy \(D'\) for
\(\nu\mapsto(\Phi_\kappa(\nu))_{R'}(m_0)\). This
lemma uses `exists_local_frechet_of_eisensteinContinuation` to obtain local meromorphic
representations with values in a Fréchet space of uniform moderate growth at a fixed
exponent and level. Evaluation of the constant term at \(m_0\) is a continuous linear
functional on that space (`subgroupConstantTermEvalCLM`). On the given holomorphy domain,
joint continuity and compactness give holomorphy of the integral
(`differentiableOn_subgroupConstantTerm`). In the zero matrix size case the integrand is
constant and the quotient measure is a probability measure.

Composing with \(\mu\mapsto\mu'\) and multiplying by \(\delta(m_0)^{1/2}\) transport the
meromorphy to \(D\) by `IsMeromorphicInCoordinatesOn.comp_linearEquiv` and
`IsMeromorphicInCoordinatesOn.mul`. The displayed identity on \(D\) and
`IsMeromorphicInCoordinatesOn.congr_mono` give the result for \(E(\mu)_R(g)\).

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, Journal
  of the American Mathematical Society 37 (2024), 187–234. The theorem in §2.3, part (1)
  (p. 191), supplies the meromorphic continuation and automorphy at regular points, applied
  here on \(M_J\). §7.1 (pp. 210–211) describes the spaces of uniform moderate growth.
  [Bernstein–Lapid](https://doi.org/10.1090/jams/1020)
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in
  *On Certain L-Functions*, Clay Mathematics Proceedings 13, American Mathematical Society
  (2011), pp. 309–331. The formula preceding (12) in §6, p. 322, concerns constant terms
  along \(R\subseteq Q\) of the relative summands \(E^Q_{Q_w}\). The exponent inclusion (13)
  is extended by analytic continuation at regular parameters. The theorem here establishes
  meromorphy of constant terms of this kind for a fixed inducing form.
- P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
  109107. Equations (3.5) and (4.1) give the normalized Levi restriction and the slice
  characterization of relative Eisenstein series.
  [Delorme](https://doi.org/10.1016/j.aim.2023.109107)
