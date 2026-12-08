# Domination of the sum over the rational torus for spherical pure tensors

In Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHES 59 (1984), §II.1–II.2, a section
\(f_0\) induced from \(\tilde H_{n,\mathbb A} \tilde Z_{\mathbb A}\) is written as
\(f_0(g) = \sum_t f(\sigma(t) g)\) with \(f\) induced from \(\tilde H_{*,\mathbb A}\), and the sum is
exchanged with the integrals defining Whittaker coefficients. This module bounds the sum of absolute
values for the functions \(f\) used there: pure tensors that are spherical outside a finite set of
places. It combines the local support and power Selmer finiteness
(`finite_image_mk_kpRationalPowerCenterTorus_of_pureTensor`, module `KPStarSectionSelmerSupport`),
the identification of the local factors with spherical vectors
(`kpNumberField_eq_kpLocalSphericalVector_of_pureTensor`, module
`KPMaximalAbelianSphericalFactors`), and the spherical majorant
(`exists_kpRationalTorusNormSum_le_iwasawaWeight`, module `KPStarSectionMajorant`).

Notation: \(p\) = `kpNumberFieldAdelicProjection D`; \(\sigma\) is a lift of \(\mathrm{GL}_r(K)\) with
\(p\circ\sigma\) the inclusion of rational points; `kpRationalTorusNormSum D c σ f x` is
\(\sum_\tau \lVert f(\sigma(\mathrm{diag}(t_\tau))\,x)\rVert\) in \([0,\infty]\), over
\(\tau \in (K^\times)^r/\)`kpRationalPowerCenterTorus D c σ` with representatives \(t_\tau\);
`iwasawaWeight K r s g` is \(\prod_i \lVert g\rVert_i^{s_i}\) for the Iwasawa norms of \(g\);
\(\rho\) = `borelRho r`; \(f_\nu\) = `flatBorelFamily p f ν`.

## Results

- `GenuineAutomorphic.iwasawaWeight_add`: \(\mathrm{weight}_s(g)\,\mathrm{weight}_{s'}(g) =
  \mathrm{weight}_{s+s'}(g)\).
- `kpStarExceptionalPlaces D H` (definition): the set of places \(v\) that are not tame
  (`kpNumberFieldTamePlaces`) or at which \(\tilde K_v \cap \tilde H_v \not\le H_v\), where
  \(\tilde K_v\) = `D.liftedLevel v` and \(\tilde H_v\) = `kpLocalTorusPreimage D v`.
- `kpStarExceptionalPlaces_finite`: for a family `H` with `IsKPLocalMaximalAbelianFamily D H`, this
  set is finite.
- `tsum_enorm_flatBorelFamily_eq`: for any \(f\), \(\nu \in \mathbb C^r\) and \(x\),
  \[ \sum_\tau \lVert f_\nu(\sigma(\mathrm{diag}(t_\tau))\,x)\rVert =
  \mathrm{weight}_{\mathrm{Re}\,\nu}(p(x)) \cdot \text{`kpRationalTorusNormSum D c σ f x`}. \]

On the number field cover \(D_0\) = `kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` (namespace
`WeilHilbertSymbol`, under `hcoeff`), with the topologies, `hOpen`, `hπ`, `hA` and the lift
\(\sigma\) as in the statement of the expansion, assume:

- \(\varepsilon\) is an injective character of the roots of unity and
  \(\omega(\iota(a)) = \varepsilon(a)\) on the coefficients; \(\omega\) has real exponent \(l\)
  (`IsKPEisensteinExponent D₀ c ω l`);
- \(H\) satisfies `IsKPLocalMaximalAbelianFamily D₀ H`, and \(\omega'\) is a character of
  \(\tilde H_{*,\mathbb A}\) = `kpAdelicLocalProduct D₀ H` with \(\omega'(m) = \omega(m)\) on
  `kpPowerCenterPreimage D₀ c`;
- \(f\) lies in `borelInducedFunctions p (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ)
  (kpAdelicLocalProduct D₀ H) hB ω'`;
- \(S\) is a finite set of places, \(f(\text{coverMap}(x)) = \prod^{f}_v F_v(x_v)\) for local
  functions \(F_v\) with \(F_v = 1\) on \(\tilde K_v\) for \(v \notin S\), and \(f\) is right invariant
  under `(D₀).liftedLevelAway S`.

Then:

- `exists_kpRationalTorusNormSum_le_of_pureTensor`: there is \(M \in [0,\infty)\) with
  `kpRationalTorusNormSum D₀ c σ f x` \(\le M\,\mathrm{weight}_{l+\rho}(p(x))\) for all \(x\).
- `exists_tsum_enorm_flatBorelFamily_le_of_pureTensor`: there is \(M \in [0,\infty)\) with
  \(\sum_\tau \lVert f_\nu(\sigma(\mathrm{diag}(t_\tau))\,x)\rVert \le
  M\,\mathrm{weight}_{l+\mathrm{Re}\,\nu+\rho}(p(x))\) for all \(\nu\) and \(x\).

## Proofs

**Weights.** Both sides are products over \(i\) of powers of the positive real
\(\lVert g\rVert_i\); use \(a^{s}a^{s'} = a^{s+s'}\).

**Finiteness.** All but finitely many places are tame (`eventually_kpNumberFieldTamePlaces`), and
the last condition of `IsKPLocalMaximalAbelianFamily` says that
\(\tilde K_v \cap \tilde H_v \le H_v\) for all but finitely many \(v\).

**Flat deformation.** \(f_\nu(g) = h_\nu(p(g))\,f(g)\) with the Iwasawa height character \(h_\nu\)
(`flatBorelFamily_eq_borelIwasawaHeightCharacter`), and \(p(\sigma(\mathrm{diag}(t)))\) is a rational
element of the Borel subgroup (`diagonalMatrixUnits_mem_singletons_parabolic`), which does not change
the height (`borelIwasawaHeightCharacter_rational_mul`). Since
\(\lvert h_\nu\rvert = \mathrm{weight}_{\mathrm{Re}\,\nu}\) (`norm_borelIwasawaHeightCharacter`), the
common factor is pulled out of the sum (`ENNReal.tsum_mul_left`).

**Domination.** If \(f\) vanishes on the image of `coverMap`, which is surjective, then \(f = 0\) and
\(M = 0\) works. Otherwise:

1. \(f\) is genuine: for a root of unity \(a\), \(\iota(a)\) lies in the power center over the identity
   matrix, so the induced law gives \(f(\iota(a)e) = \omega(\iota(a))\,f(e) = \varepsilon(a) f(e)\)
   (the modulus factor at the identity matrix is \(1\)).
2. Let \(S' = S \cup\) `kpStarExceptionalPlaces D₀ H`, a finite set. For \(v \notin S'\) the place is tame
   and \(\tilde K_v \cap \tilde H_v \le H_v\), so
   `kpNumberField_eq_kpLocalSphericalVector_of_pureTensor` (with the unipotent lifts of
   `kpNumberFieldUnipotentLiftFamily`, the induced law, genuineness and the level invariance) gives
   \(F_v\) = `kpLocalSphericalVector D₀ hA v (H v) (kpLocalSphericalCharacter D₀ H hB ω' v)`.
3. Hence, for every compact set \(C\) of ideles, `finite_image_mk_kpRationalPowerCenterTorus_of_pureTensor`
   (applied with \(S'\)) shows that the contributing tuples have finite image modulo
   `kpRationalPowerCenterTorus D₀ c σ`.
4. `exists_kpRationalTorusNormSum_le_iwasawaWeight` now gives the bound.

For the flat deformation, `tsum_enorm_flatBorelFamily_eq` and the previous bound give
\(\mathrm{weight}_{\mathrm{Re}\,\nu}(p(x)) \cdot M \cdot \mathrm{weight}_{l+\rho}(p(x))\), and the two weights
combine by `GenuineAutomorphic.iwasawaWeight_add`.
