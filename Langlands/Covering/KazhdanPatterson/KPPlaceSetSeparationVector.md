# The separating vectors of the place-set Jacquet integrals

The module `Langlands.Covering.KazhdanPatterson.KPPlaceSetSeparationVector` defines the local
factors of the sections `f ∈ 𝓕_*(ω')` used to prove `KPPlaceSetWhittakerSeparationStatement`, and
shows that their restricted tensor product lies in `𝓕_*(ω') = borelInducedFunctions` and is a pure
tensor spherical outside `S`. At a place `v ∈ S` the factor vanishes outside
`e_v H_v Ñ_v w_v⁻¹ Ñ_v`, whose projection lies in `B q_v(w_v)⁻¹ N` (`B` the upper triangular Borel
subgroup, `N` the upper unitriangular group, `Ñ_v` its canonical lift). At the finite places of
`S`, with `φ v` the indicator function of a small open subgroup, these are the small-subgroup
vectors of the construction in the proof of Lemma I.3.1 of Kazhdan and Patterson (*Metaplectic
forms*, Publ. Math. IHÉS 59 (1984), printed p. 75), which takes a section supported on
`B̃_* η L w₀`; at the infinite places, with `φ v` a smooth bump, they are its archimedean
adaptation. Outside `S` they are the normalized spherical vectors (Lemma I.1.3, p. 60, and §II.2,
pp. 118–119). All declarations are in the namespace `Langlands.KazhdanPatterson`.

The setting is that of the statement: a restricted product cocycle `D` over the tame levels of a
number field `K` (local covers `E_v` with projections `q_v`, lifted levels `L v`), a family `H` of
local maximal commutative subgroups of the torus preimages (`IsKPLocalMaximalAbelianFamily`, `hH`)
whose restricted product `H̃_*` lies in the preimage of the Borel subgroup (`hB`), a character `ω'`
of `H̃_*`, and its local characters `λ_v = kpLocalSphericalCharacter D H hB ω' v`.

## The local factors

- `kpConjCharacter e he λ`: for a subgroup `H` normalized by `e`, the character `h ↦ λ(e h e⁻¹)`.
- `kpSeparationCharacter D hH hB ω' v e`: the character `μ_v(h) = λ_v(e h e⁻¹)` of `H v`, for `e` in
  the torus preimage `H̃_v`, which normalizes `H v` (`IsKPLocalMaximalAbelian.conj_mem`).
- `kpSeparationFactor D hA hH hB ω' S e wt φ v`, for a finite set `S` of places, `e v ∈ H̃_v`,
  `wt v ∈ E_v` and functions `φ v` on `E_v`: at `v ∈ S` the cell factor
  `g ↦ Φ_v((e v)⁻¹ g (wt v))` (`kpLocalCellFactor`) for the character `μ_v` and the function
  `φ v`; at `v ∉ S` the spherical vector `kpLocalSphericalVector` for `λ_v`.

## Local laws

Assume the places outside `S` are tame (`hS`; then the infinite places lie in `S`,
`inr_mem_of_tame`), `λ_v` is trivial on `L v ∩ H v` for `v ∉ S` (`hlam`), and for `v ∈ S` the
conjugate `q_v(wt v)⁻¹ u q_v(wt v)` is lower unitriangular for every upper unitriangular `u` (`hw`).

- `kpSeparationFactor_mul_left` (theorem): `F_v(m g) = λ_v(m) F_v(g)` for `m ∈ H v`: at `v ∈ S` by
  `kpLocalCellFactor_mul_left`, since `μ_v((e v)⁻¹ m (e v)) = λ_v(m)`, and outside `S` by the law of
  the spherical vector.
- `kpSeparationFactor_unipotent_mul` (theorem): left invariance under the canonical lift of the
  upper unitriangular group.
- `kpSeparationFactor_mul_liftedLevel`, `kpSeparationFactor_liftedLevel` (theorems): for `v ∉ S`,
  right invariance under `L v` and the value `1` on `L v`.
- `kpLocalSphericalCharacter_inl` (theorem): if `ω'` equals a character `ε` of the coefficients on
  the central elements `inl a`, so does `λ_v`.
- `isGenuineLocalFactors_kpSeparationFactor` (theorem): under these hypotheses the factors satisfy
  `IsGenuineLocalFactors ε`: they are genuine for `ε` by the left law at `inl a`, which lies in
  `H v` (`IsKPLocalMaximalAbelian.ker_le`), and equal to `1` on `L v` outside the finite set `S`.

## Right invariance at the finite places of `S`

- `exists_isOpen_mul_eq_of_conj` (theorem): a function right invariant under `w₀ K' w₀⁻¹`, `K'` an
  open subgroup, is right invariant under an open neighbourhood of the identity.
- `exists_isOpen_kpSeparationFactor_mul_eq` (theorem): at `v ∈ S`, if `φ v` is the indicator
  function of an open subgroup `K'` with `IsKPCellFactorization (H v) Ñ_v ((wt v)⁻¹ Ñ_v (wt v)) K'`
  on whose elements of `H v` the character `μ_v` is trivial, the factor at `v` is right invariant
  under an open neighbourhood of the identity (`kpLocalCellFactor_indicator_mul_right`).

## The global vector

- `restrictedTensor_kpSeparationFactor_mem_borelInducedFunctions` (theorem): **the separating
  vector lies in `𝓕_*(ω')`.** Assume moreover that the lifted levels outside `S` are open, that
  `ω'` is continuous and equal to `ε` on the coefficients, that the factors at the finite places of
  `S` are right invariant under open neighbourhoods of the identity, and that the factors at the
  infinite places have smooth slices as in `IsGenuineLocalFactors.isArchimedeanSmooth_restrictedTensor`.
  Then `f = D.restrictedTensor (kpSeparationFactor …)` lies in `borelInducedFunctions` for the
  unipotent lift family `kpNumberFieldUnipotentLiftFamily`, `H̃_*` and `ω'`. It is smooth in the
  archimedean directions (`IsGenuineLocalFactors.isArchimedeanSmooth_restrictedTensor`); it has
  finite level (`IsGenuineLocalFactors.hasFiniteLevel_restrictedTensor`, with the neighbourhoods
  given at the finite places of `S`, the lifted levels outside `S`, and at the infinite places the
  neighbourhoods of `exists_isOpen_eq_one_of_right_eq_one`, whose elements over the identity are
  trivial); it is continuous by `continuous_of_archimedeanSmooth_of_hasFiniteLevel`; and the left
  laws come from `IsGenuineLocalFactors.restrictedTensor_kpAdelicLocalProduct_mul` and
  `IsGenuineLocalFactors.restrictedTensor_unipotentLift_mul`.
- `isKPSphericalPureTensorOutside_restrictedTensor_kpSeparationFactor` (theorem): **the separating
  vector is a pure tensor spherical outside `S`** (`IsKPSphericalPureTensorOutside D S f`): the
  factors equal `1` on `L v` for `v ∉ S` and give `f` as a restricted product, and `f` is right
  invariant under `D.liftedLevelAway S`
  (`IsGenuineLocalFactors.restrictedTensor_mul_mem_liftedLevelAway`).
