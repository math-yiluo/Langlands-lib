# The separation of the cosets `H̃_{*,𝔸}(S) η` by the Jacquet integrals

The module `Langlands.Covering.KazhdanPatterson.KPPlaceSetSeparationProof` proves
`KPPlaceSetWhittakerSeparationStatement` (module
`Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerSeparationStatement`), the global form of
Lemma I.3.1 of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §I.3,
p. 74; proof p. 75) at the places of a large finite set `S`, in the place-set setting of §II.2,
pp. 118–119, on the number field cover of `GL_r(𝔸_K)` built from their
Hilbert symbol. The notation is that of `KPPlaceSetWhittakerSeparationStatement.md`. All
declarations are in the namespace `Langlands.KazhdanPatterson`.

The proof does not factor `Λ_S` over the places. For `η ∈ H̃_𝔸(S)` it takes the section `f`
whose local factors are, at the places of `S`, the functions `g ↦ Φ_v(η_v⁻¹ g w_v)` (`w_v` over
the longest Weyl element) with `Φ_v` vanishing outside the set of products
`H_v Ñ_v (w_v⁻¹ Ñ_v w_v)` (so the factor vanishes outside `η_v H_v Ñ_v w_v⁻¹ Ñ_v`, whose projection
lies in `B q_v(w_v)⁻¹ N`) and concentrated near the identity along `w_v⁻¹ Ñ_v w_v` (through the
indicator function of a small open subgroup at a finite place, as in the proof of Lemma I.3.1 on
p. 75, and a smooth bump at an infinite place, its archimedean adaptation), and the normalized
spherical vectors outside `S` (`kpSeparationFactor`, `KPPlaceSetSeparationVector`). Off the coset `H̃_{*,𝔸}(S) η` the integrand
of `Λ_S(·, f_ν)` vanishes identically. At `η` the integrand is a nonnegative function with compact
support times a character value of real part at least `1/2` on that support, so the integral is
nonzero (`KPPlaceSetSeparationIntegral`). The element `f₀` is the sum of `f` over the rational
torus (`KPPlaceSetSeparationSum`).

Kazhdan and Patterson's *Corrections to Metaplectic forms* (Publ. Math. IHÉS 62 (1985), p. 419)
point out that the Jacquet integrals of the spherical vectors need not vanish off `H̃_{*,v}`, and
correct the expansion of pp. 119–120. The argument here does not use such a vanishing: the
integration runs over `G̃_𝔸(S)`, whose components outside `S` lie in the lifted levels, and there
only the value of the spherical vectors on the lifted levels enters.

## Helpers and characters

- `permGL_revPerm_conj_mem_upperUnipotent` (theorem): for the permutation matrix `P` of the
  reversal of `Fin r`, `P l P⁻¹` is upper unitriangular for every lower unitriangular `l`.
- `continuous_units_of_continuous_val` (theorem): a homomorphism `χ : G →* ℂˣ` from a topological
  group with `g ↦ χ(g)` continuous into `ℂ` is continuous.
- `continuous_kpLocalSphericalCharacter` (theorem): if the lifted levels are open at almost all
  places, the local projections are local homeomorphisms, the `H v` lie in the torus preimages and
  `ω'` is continuous for the adelic topology, then the local characters
  `λ_v = kpLocalSphericalCharacter D H hB ω' v` are continuous: `λ_v` is `ω' δ_B^{1/2}` composed
  with the continuous local embedding, and `δ_B^{1/2}` is continuous on the torus preimage
  (`continuous_borelHalfModulus_of_le_borelTorusPreimage`).
- `continuous_kpSeparationCharacter` (theorem): the characters `h ↦ λ_v(e h e⁻¹)` are then
  continuous as well.
- `projection_eq_permGL_revPerm` (theorem): if `σ(P_{w₀}) = D.coverMap b`, every component `b_v`
  lies over the permutation matrix `P_{w₀}` in `GL_r(K_v)`, because `σ` lifts the rational
  embedding.

## The local data at the places of `S`

- `eventually_matrix_conj_entry_mem` (theorem): for a neighbourhood `Ω` of `0`, the entries above
  the diagonal of `B M B⁻¹` lie in `Ω` for `M` near the identity matrix.
- `eventually_projection_conj_entry_mem` (theorem): the entries above the diagonal of
  `q_v(w g w⁻¹)` lie in `Ω` for `g` near the identity of the local cover.
- `exists_kpSeparationFactor_localData` (theorem): **the local data of the separating vector at the
  places of `S`.** Let the places outside `S` be tame, `ω'` continuous, the local projections local
  homeomorphisms, and, at the places of `S`, `q_v(w_v)⁻¹ u q_v(w_v)` be lower unitriangular for
  every upper unitriangular `u` and `q_v(w_v) l q_v(w_v)⁻¹` upper unitriangular for every lower
  unitriangular `l`. For neighbourhoods `Ω v` of `0` (`v ∈ S`) there are functions `φ_v` such that,
  at every `v ∈ S`, `φ_v` is real, nonnegative and nonzero at `1`, and `φ_v(g) ≠ 0` puts the
  entries above the diagonal of `q_v(w_v g w_v⁻¹)` into `Ω v`; the factors at the finite places of
  `S` are right invariant under open neighbourhoods of the identity; the factors at the infinite
  places have smooth slices; and the separation hypothesis of
  `exists_nhds_separation_restrictedTensor_kpSeparationFactor` holds. At a finite place `φ_v` is
  the indicator function of an open subgroup `K'_v` given by
  `exists_isKPCellFactorization_separation_inl` inside the neighbourhood of
  `eventually_projection_conj_entry_mem`, for the continuous character
  `kpSeparationCharacter`; right invariance comes from `exists_isOpen_kpSeparationFactor_mul_eq`.
  At an infinite place `φ_v = b_v ∘ q_v` for the bump `b_v` of
  `exists_smooth_kpLocalCellFactor_inr`, supported in the intersection of the neighbourhood of
  `exists_nhds_separation_inr` and that of `eventually_matrix_conj_entry_mem`.

## Assembly

- `kpPlaceSetWhittakerSeparationProperties_of_commute` (theorem): **the separation of the cosets
  for a general restricted product cover.** For a restricted product cocycle `D` over the tame
  levels with open lifted levels at almost all places and local projections that are local
  homeomorphisms, if `H̃_{n,𝔸} Z̃_𝔸` commutes with `H̃_𝔸` (`hcent`) and `μ` is an additive Haar
  measure, then `KPPlaceSetWhittakerSeparationProperties` holds.

  Let `C₀` be a compact neighbourhood of `0` in `𝔸_K`, `δ = 1 / (2 (r² + 1))`, and take a box
  (`exists_finset_kpAdeleEval_box_subset`), given by a finite set `T_ψ` of places and
  neighbourhoods `U v` of `0`, inside the neighbourhood of the `y ∈ C₀` with `‖ψ(-y) - 1‖ < δ`.
  The set `S₀` is the union of `T_ψ`, of a finite set `T_χ` containing the places that are not
  tame and outside of which `λ_v` is trivial on `L_v ∩ H v`
  (`exists_finset_kpLocalSphericalCharacter_eq_one`), and of the finite sets of places where `L_v`
  is not open, where `L_v ∩ H̃_v ⊄ H v`, and where the component `b_v` of `σ(P_{w₀}) = D.coverMap b`
  is not in `L_v`. For `S ⊇ S₀` and `η = D.coverMap a ∈ H̃_𝔸(S)` (with `a_v ∈ L_v` outside `S`),
  set `e_v = a_v`, `w_v = b_v`, `Ω v = U v ∩ O_v`, and take the functions `φ_v` of
  `exists_kpSeparationFactor_localData`. The section `f` is the restricted tensor product of
  `kpSeparationFactor`; it lies in `𝓕_*(ω')`
  (`restrictedTensor_kpSeparationFactor_mem_borelInducedFunctions`) and is a pure tensor spherical
  outside `S` (`isKPSphericalPureTensorOutside_restrictedTensor_kpSeparationFactor`). Its sum over
  the rational torus `f₀ = kpRationalTorusSum D c σ f` lies in `𝓕₀(ω)`
  (`kpRationalTorusSum_mem_kpEisensteinSections`), with the separation property from
  `exists_nhds_separation_restrictedTensor_kpSeparationFactor` and the commutation of
  `H̃_{n,𝔸} Z̃_𝔸` with the rational diagonal elements from `hcent`. Item 3 is
  `kpPlaceSetWhittakerIntegral_kpSeparationFactor_ne_zero` (for `y` with `y_v ∈ Ω v` on `S` and
  `y_v ∈ O_v` off `S`, the box gives `y ∈ C₀` and `‖ψ(-y) - 1‖ < δ`), and item 4 is
  `kpPlaceSetWhittakerIntegral_flatBorelFamily_kpSeparationFactor_eq_zero`.
- `kpPlaceSetWhittakerSeparation` (theorem): **`KPPlaceSetWhittakerSeparationStatement`.** On the
  number field cover `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData` built from the Hilbert
  symbol, `H̃_{n,𝔸} Z̃_𝔸` is central in `H̃_𝔸` (`kpPowerCenterPreimage_central`): by the commutator
  formula for diagonal lifts in terms of the inverse idelic Hilbert pairing
  (`kpIdelicDiagonal_commute_iff`), which is skew (`ideleHilbertPairing_swap`), and since the
  `n`-th roots of unity are killed by `n`. The measure of the statement is an additive Haar
  measure (the first component of its hypothesis `IsCovolumeOneAdeleHaar`), so `kpPlaceSetWhittakerSeparationProperties_of_commute` applies.
