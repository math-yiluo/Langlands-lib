# Proof of convergence on the strict tempered chamber

`Langlands.Plancherel.temperedIntertwining` proves
`TemperedIntertwiningStatement`, the convergence assertion of
J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques,
d’après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), IV.2.1, p. 284.
The statement module compares the signs of the coroot tests and identifies
the tempered coefficient condition on the given Levi. We explain the
argument in Lean, including the passage from the opposite radical to a
general pair.

Write \(P=MU\), \(P'=MU'\), \(V=\bar U\) and \(H=V\cap U'\). All these
groups below are groups of points. `parabolic_isOpenCellContraction` gives
the chart \(c:H\simeq (U\cap U')\backslash U'\) sending \(x\) to its class.
Its inverse supplies representatives in \(V\). For such a representative
choose \(x=b\kappa\) with \(b\in P\), \(\kappa\in K\), and let \(m\) be the
Levi projection of \(b\). Denote the matrix norm by \(N\), the height
\(\log N\) by \(\sigma\), and the source half modulus by \(\Delta\).

## Decay of the twist

`TemperedIntegral.eventually_region` uses additivity of the normalized real
part. On each separating root the test for \(\chi^k\psi\) is affine in
\(k\), with strictly positive slope, for any fixed unramified \(\psi\).
Finiteness makes the eventual lower bound simultaneous. This argument
includes the case of no separating roots.

In `strict_decay`, the half modulus is unramified because its kernel is
open and contains the common kernel of the rational norm characters. Take
\(\psi=\Delta^{-1}\). Use `parabolicOppositeCharacterDecay_of_statements`
with exponent one and a sufficiently large positive integer \(k\).
Evaluating at the chosen character cancels the half modulus and gives
\[
  |\chi(m)|^k \le D N(x)^{-1}.
\]
The projection bound `exists_rationalMatrixNorm_projection_le` gives
\(N(m)\le c_0 N(x)\). Thus \(|\chi(m)|^k N(m)\le\max(1,Dc_0)\).
Taking logarithms and using exponential decay with rate \(1/k\),
`log_decay` gives, for every real \(t\),
\[
   |\chi(m)|\le E_t (1+\sigma(m))^{-t}.
\]
The integer \(k\) can depend on the gaps for the given character.

## Scalar coefficients and the opposite weight

Fix an induced section \(f\) and a smooth dual vector \(\ell\) of the
twist. `scalar_bound` transports \(\ell\) to the smooth dual of the
original representation. For a value \(v=f(\kappa)\), temperedness bounds
the untwisted coefficient by \(C_v\Xi^M(m)(1+\sigma(m))^{r_v}\).
Use the preceding estimate with \(t=r_v+d\). The section is locally
constant, so it takes only finitely many values on the compact \(K\).
Taking one upper bound for the resulting constants and applying covariance
of normalized induction gives
\[
  |F(c(x))|\le C\,\Delta(m)\,\Xi^M(m)(1+\sigma(m))^{-d},
\]
where \(F\) is the scalar quotient integrand at the identity and
\(\Delta(m)\) here denotes the positive real norm of the half character.

`opposite_hom` identifies the pushed-forward negative split cocharacter
with the inverse source cocharacter. Its unipotent radical is \(V\)
by `opposite_radical`, and inversion recovers the source radical \(U\).
`exists_weight` applies `oppositeIwasawaLeviWeightIntegrability` at the
identity of the Levi for this opposite index. In the factorization
\(b=m(m^{-1}b)\) the second factor belongs to \(U\).
`Jacquet.closedRestrictCharacter_congr` identifies the two moduli at the
same ambient point, hence also their half characters. We obtain \(d\)
and an integrable \(w\) on \(V\) bounding the weight displayed above
without \(C\), for **every** such factorization of a point of \(V\).
For \(k_0\in L=K\cap V\), the factorization
\(xk_0=b(\kappa k_0)\) retains \(m\). Consequently
\(|F(c(x))|\le Cw(xk_0)\) throughout \(xL\).

## Integrating over the chart

`integrable_of_compact_thickening` integrates
\(\mathbf 1_{xL}(y)|F(c(x))|\) on \(H\times V\) with left Haar measures.
Integrating in \(y\) first contributes the finite positive mass of \(L\).
For fixed \(y\), if \(y\in aL\) for one \(a\in H\), then every contributing
\(x\) lies in \(a(H\cap L)\). This has finite mass by closedness of the
embedding. The other iterated integral is therefore bounded by a constant
times the integral of \(|Cw|\). Tonelli gives integrability on \(H\).

In `integrable_chart`, the quotient measure transported along \(c^{-1}\)
is regular and right invariant. The chosen left Haar measure on \(H\)
is also right invariant by the compact open subgroup cover of \(V\).
Inverting the transported measure gives a multiple of this left Haar
measure by uniqueness. Inverting back and applying uniqueness also to
the inverse Haar measure proves integrability for the transported measure,
hence for the specified quotient measure.

Finally `scalarDomain_eq_top_iff_integrable_at_one` handles all evaluation
points by right translation. The structural squared-modulus comparison
and admissibility of the twist allow `scalarDomain_eq_domain` to recover
the full domain. `fullSourceIntertwiner_spec` then gives `HasIntegral`
for every section with the same compatible quotient measure.
