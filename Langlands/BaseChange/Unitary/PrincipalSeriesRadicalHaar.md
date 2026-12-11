# Normalized Haar measures on closed subgroups

Let `G` be a locally compact topological group, `K` a compact open subgroup
(`Shimura.CompactOpenLevel G`) and `H` a closed subgroup of `G`.

## Definitions

* `PrincipalSeries.subgroupMeasurableSpace H` is the Borel σ-algebra of `H`, used as a local
  instance; `subgroupBorelSpace` records that it is Borel.
* `levelHaarOn K H hH` is the Haar measure `BorelData.compactOpenHaar` of `H` normalized by the
  compact open subgroup `H ∩ K` of `H` (`BorelData.restrictLevel`). It is a regular Haar
  measure (`isHaarMeasure_levelHaarOn`, `regular_levelHaarOn`) and gives `H ∩ K` volume one
  (`levelHaarOn_level`). This is the measure `du` with `du(U_n ∩ K) = 1` in
  `BorelData.SphericalCFunctionStatement`.

## Unimodular subgroups

Assume `G` is nonarchimedean and the inner automorphisms of `H` have Haar modulus one
(`Aubert.General.IsUnimodularModulus H hH`).

* `levelHaarOn_map_mul_right`: right translation by `h ∈ H` preserves `levelHaarOn K H hH`.
  The pushforward under `x ↦ x h` is the pushforward of the left translate `x ↦ h x` under
  conjugation by `h⁻¹`, and conjugation preserves the measure because its modulus is one
  (`HaarModulus.normalizerCharacter_smul_map`).
* `isMulRightInvariant_levelHaarOn` is the corresponding instance, under `Fact` of the
  unimodularity.
* `levelHaarOn_map_inv` (for second countable `G`): inversion preserves the measure. The
  pushforward under inversion is a left invariant regular measure, hence a multiple
  `c μ` (`Measure.isMulLeftInvariant_eq_smul`); `H ∩ K` is stable under inversion, which gives
  `c = 1`.

## Product decompositions

`map_prod_levelHaarOn` (for second countable `G`): let `A`, `C`, `H` be closed subgroups with
`C` and `H` unimodular, let `s ∈ G`, and let `e : A × C ≃ₜ H` be a homeomorphism with
`e(a, c) = s a s⁻¹ c` such that `e(a, c) ∈ K` if and only if `a ∈ K` and `c ∈ K`. Then the
pushforward under `e` of the product of `levelHaarOn K A hA` and `levelHaarOn K C hC` is
`levelHaarOn K H hH`.

Proof: let `f(a, c) = e(a, c⁻¹) = s a s⁻¹ c⁻¹`. The pushforward `ν` of the measure of `H`
under `f⁻¹` is left invariant on the product group `A × C`: left translation by `(a', c')`
corresponds under `f` to left translation by `s a' s⁻¹` and right translation by `c'⁻¹` in
`H`, and the measure of `H` is right invariant because `H` is unimodular. By uniqueness of
Haar measure (`Measure.isMulLeftInvariant_eq_smul`), `ν` is a multiple of the product
measure, and the multiple is one because both give `(A ∩ K) × (C ∩ K)` volume one (by the
compatibility of `e` with `K`). Pushing forward by `f = e ∘ (id × inversion)` and using the
invariance of the measure of `C` under inversion (`levelHaarOn_map_inv`) gives the claim.

These are the measures of the standard intertwining integrals in Casselman, *The unramified
principal series of p-adic groups I. The spherical function*, Compositio Math. 40 (1980), §3,
where decompositions of the radicals along products of Weyl elements whose lengths add give
the factorization of the intertwining operators (`IsIwasawa.hasSphericalIntegral_mul` in
`PrincipalSeriesIntertwiningFactorization`).
