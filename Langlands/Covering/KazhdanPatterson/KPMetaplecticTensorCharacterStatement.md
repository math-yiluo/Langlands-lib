# Character values of metaplectic tensor products on the determinant-power subgroup

`KPMetaplecticTensorCharacterStatement` states a character consequence of
Zou's Corollary 2.4 for full general linear blocks. This module states the
implication and does not prove it.

## Formula

Let \(B=(r_1,\ldots,r_k)\) be a nonempty composition of \(r\). Let
\(\pi_i\) be irreducible admissible genuine smooth representations of the
covers of \(\mathrm{GL}_{r_i}(F)\). For each \(i\), choose a lift \(y_i\)
whose projected determinant belongs to \(F^{\times n}\), and suppose the
character of \(\pi_i\) has local value \(a_i\) at this lift. For an admissible
metaplectic tensor product \(\tau\) of the \(\pi_i\), the assertion is
\[
  \Theta_\tau(q(y))=
  \frac{\prod_i d_F(d_{r_i})}{d_F(d_r)}\prod_i a_i,
  \qquad d_s=\gcd(n,2sc+s-1),\qquad d_F(m)=m|m|_F^{-1/2}.
\]
`kpCenterDegree` gives \(d_s\) and `kpLocalDegreeFactor` gives \(d_F\)
using the residue-normalized absolute value. The real ratio is cast to
\(\mathbb C\).

Both the hypotheses and the conclusion use `JacquetLanglands.HasCharacterValue`
on the respective **full** block covers and covered Levi. For each Borel
Haar measure, the distribution character must equal the given scalar
times integration on all test functions supported in some open neighbourhood
of the point. The implication requires neither regular semisimplicity nor a
presentation of the projected matrices as powers. It makes no assertion that
the block values exist everywhere.

## Covers and comparison

The cover data are those of `KPInducedProductLiftStatement`. The field and
representation spaces lie in `Type`. The nonarchimedean local field \(F\)
has characteristic zero and contains a primitive \(n\)-th root of unity,
with \(n>0\). The data include nonvanishing of \(n\) in \(F\) and the
exponent bound on \(\mu_n(F)\). The pairing `H` is the Hilbert norm residue
pairing or its inverse. In each rank \(s\) the Steinberg projection has
central kernel and the coefficient map `ψ s` sends the Steinberg defects
to the inverse pairing. `K s` is the resulting untwisted cocycle and
`G s` multiplies it by `determinantTwist H c` for \(c\in\mathbb Z\).
`D s` supplies the local splitting topology. All representations use the
same faithful coefficient character `ε`.

Put `κ i = K (B.size i)`. The comparison `m` maps the block cocycle to
`G r` over the Levi embedding and the identity on coefficients. The
hypothesis `IsGenuineMetaplecticTensorProduct` says that \(\tau\) is
irreducible, the ambient centre acts by the specified character \(\omega\),
and the descended tensor of the restricted blocks admits a nonzero
intertwiner into the restriction of \(\tau\). Thus the action on the
common central subgroup must agree. Each `y i` belongs to
`powerFactorPreimage B n κ H c i`. To form \(q(y)\), apply the projection of
`localAmbientPowerPresentation B n κ H c (G r) m hA hB`, then
`coveredLeviPowerEquiv B n (G r)`, then include into `leviPreimage B (G r)`.
This is the map in `coveredLeviBlockPowerTensor_apply`. The same `m` occurs
in the hypothesis and the conclusion.

## Derivation from the source

Take \(\gamma_i=(r_i)\), so \(\gamma=\beta=B\) in Zou's notation. Write
\(T\) for the tensor of the restrictions descended through the central
product. Corollary 2.4 identifies \(\prod_i d_F(d_{r_i})\) copies of \(T\)
with \(d_F(d_r)\) copies of the restriction of \(\tau\) to the blockwise
determinant-power subgroup. The nonzero intertwiner selects a constituent
of (2.6) by Frobenius reciprocity, with the ambient central character
selecting the compatible product. The character formula comes from
additivity on these copies and multiplicativity on the external tensor.
The latter can be tested on products of test functions in small open
sets where the central product projection is injective, since its kernel
is finite. The same Haar scaling enters the trace and the test integral.
The power subgroups are open, so these local identities give values on
the full groups. Zou applies the resulting ratio at star elements on p. 11.
The statement here uses no lifting relation.

J. Zou, *Local metaplectic correspondence and applications*, Math. Z. **305**
(2023), article 43, [doi:10.1007/s00209-023-03368-6](https://doi.org/10.1007/s00209-023-03368-6),
§§2.2–2.3, pp. 5–7, especially (2.1), (2.5), (2.6) and the degree factors,
Lemma 2.2 and Corollary 2.4, pp. 8–9, and §3.1, p. 11, first character
equality following Lemma 3.5. Literature ID `zou-2023-local-metaplectic-correspondence`,
SHA-256 `5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`.
