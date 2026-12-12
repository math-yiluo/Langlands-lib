# The corrected star map on a standard Levi subgroup

`Langlands.KazhdanPatterson.KPStarBlockCompatibilityStatement` states the block
identity of Zou, Lemma 3.5, with the normalization of `KPCharacterLift`.
Write \(z=(z_i)_i\) in the standard Levi of a nonempty block shape `B` of
\(r\), and put \(x=\operatorname{diag}(z_i)_i\). If the characteristic
polynomial of \(x^n\) is separable, then in the ambient cover
\[
  x^* = P_m\big((z_i^*)_i\big).
\]
Here \(P_m\) multiplies the images of the covered blocks on their
determinant-power subgroups. The same assertion applied to a Levi element
\(t\) with \(t^n=x^n\) gives the second equality in the lemma. Regularity
is imposed on the whole power, including separation between different
blocks. No representations or character identities enter the statement.
This module states the identity without proving it.

## Covers and comparison

The cover data agree with `KPInducedProductLiftStatement`. The field `F : Type`
is nonarchimedean local of characteristic zero. The degree \(n\) is positive,
with a primitive \(n\)-th root available in \(F\). The hypotheses `hn` and
`hA` specify that \(n\ne 0\) in \(F\) and that every coefficient in
\(\mu_n(F)\) has \(n\)-th power one. `H` is `KTheory.hilbertNormResiduePairing hζ`
or its inverse. In every rank \(s\), `hc s` gives centrality of the
Steinberg projection kernel and `ψ s` maps the kernel to \(\mu_n(F)\),
taking each Steinberg defect at \(a,b\) to \(H(a,b)^{-1}\). `K s` is the
resulting `steinbergKPCocycle` with twist zero. `G s` multiplies it by
\(H(\det g,\det h)^c\) for a common integer \(c\).

With `κ i = K (B.size i)`, `blockLeviCocycle B κ H c` implements (2.1).
Indeed, `torusPairing` contributes the factors \(H(\det g_i,\det h_j)\)
for \(i<j\) and the twist on the total determinants. Expanding the twist
by bimultiplicativity gives the twists within blocks and the cross terms
with exponents \(c+1\) and \(c\) of (2.1). The statement takes **every**
comparison `m` from this cocycle to `G r` over `B.leviEmbedding F` inducing
the identity on coefficients, as in `IsKPInducedProduct`. It imposes no
condition that the cochain be trivial. Different comparisons send a lift
of a fixed Levi element to lifts differing by a central coefficient, so
their \(n\)-th powers agree (`pow_eq_kpNthPowerLift`).

## Star normalization and the product map

Zou writes \(u(g)s(g)^n\) on p. 9. The Library uses `kpTwistedStarMap`
in every rank, so with \(d=\det g\) the formula is
\[
  g^*=H(d,d)^{-c\binom n2}\,u(g)\,s(g)^n .
\]
Here \(u=1\) for odd \(n\) and the even case uses `kpStarSign`.
`kpDeterminantStarCorrection` cancels the determinant twist accumulated
in the power of the section lift. This correction respects the block
identity because skew symmetry cancels the mixed factors of
\(H(\prod_i d_i,\prod_i d_i)\). For two blocks the remaining sign ratio
in Zou's calculation is one in odd degree and the quadratic Hilbert
symbol of the two determinants in even degree. Inverting the Hilbert
symbol convention leaves this quadratic factor unchanged.

By `projection_kpTwistedStarMap`, \(z_i^*\) projects to \(z_i^n\), whose
determinant is \((\det z_i)^n\). This supplies the membership proof in
`powerFactorPreimage B n κ H c i` for each entry of the tuple `y`.
The map \(P_m\) first applies
`(localAmbientPowerPresentation B n κ H c (G r) m hA hB).projection`
to `y`. Then `coveredLeviPowerEquiv B n (G r)` views the result in the
determinant-power subgroup of the covered Levi. The two `.val` projections
forget subgroup membership to give the equality in `(G r).Extension`.

## Source

J. Zou, *Local metaplectic correspondence and applications*, Math. Z. **305**
(2023), article 43, [doi:10.1007/s00209-023-03368-6](https://doi.org/10.1007/s00209-023-03368-6).
See §§2.1–2.3, pp. 4–6, especially (2.1) on p. 5, and §3.1, pp. 9–11,
especially Lemma 3.5 and its proof on p. 11 in the proof of Proposition 3.4.
Literature ID `zou-2023-local-metaplectic-correspondence`, SHA-256
`5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`.
