# Iwasawa coordinates for the Haar measure of an unramified similitude group

For a similitude model `C` and a standard Levi shape `P`, this module writes every similitude
as `m x k` with `m` in the standard Levi `C.standardLevi P`, `x` in the parabolic radical
`C.parabolicRadical P` and `k` in the hyperspecial subgroup `C.K.subgroup`, and expresses the
volume-one Haar measure of the similitude group in these coordinates.

## Factorization

- `exists_levi_radical_K g`: `g = m x k`. By `exists_mem_K_upperTriangular` (module
  `Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.Iwasawa`) some `g k'` with `k' ∈ K`
  is upper triangular, hence lies in the standard parabolic; `m` is its Levi projection
  `parabolicLevi` and `x = m⁻¹ g k'` lies in the radical.
- `levi_mul_radical_mem_K_iff`: `m x ∈ K` exactly when `m ∈ K` and `x ∈ K`, since the Levi
  projection maps `K ∩ P` into `K` (`parabolicLevi_mem_K`).

## Measures

- `leviHaar_eq`: the Library's Levi Haar measure `C.leviHaar P` is the Haar measure
  normalised by `K ∩ M`; the instances `isHaarMeasure_leviHaar`, `regular_leviHaar`,
  `sigmaFinite_leviHaar` and `secondCountableTopology_standardLevi` record its standard
  properties.
- `leviHaar_level`, `parabolicRadicalHaar_K_inter`: `K ∩ M` and `K ∩ N_P` have volume one.
- `measurableSet_K`: `K` is open, hence measurable.
- `compactHaar`: the restriction of the volume-one Haar measure of `G` to `K`, a probability
  measure (`isProbabilityMeasure_compactHaar`); `integral_compactHaar` rewrites its integrals
  as integrals over `K` inside `G`.
- `iwasawaMul (m, (x, k)) = m x k` and `continuous_iwasawaMul`.
- `normalizedHaar_eq_map_iwasawaMul`: the volume-one Haar measure of `G` is the image of
  `leviHaar × parabolicRadicalHaar × compactHaar` under `iwasawaMul`.

The last identity is the integration formula
`∫_G f = ∫_M ∫_{N_P} ∫_K f(m x k) dk dx dm`
for the measures normalised by `K`. The proof compares lower integrals of measurable
nonnegative functions: the Library's
`Langlands.Representation.Plancherel.LeviInvariantIwasawaExchange.lintegral_eq_iwasawa`
gives `∫_G f = ∫_K ∫_M ∫_{N_P} f(m x k)` from the factorization, the splitting of `K ∩ M N_P`
and the two volume-one statements; the order of integration is then rearranged by Tonelli's
theorem.
