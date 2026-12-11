# Haar measures on the radicals of a standard parabolic similitude group

For a standard Levi shape `P` of a similitude model `C`, this module shows that the Haar
measure `C.radicalHaar` on the upper unitriangular similitudes `N`, normalized so that the
integral points have volume one, is the image under the multiplication map
`radicalEquiv : (N ∩ M) × N_P ≃ₜ N` of the product of the volume-one Haar measures on the
Levi Borel radical `N ∩ M` and on the parabolic radical `N_P`. As a consequence, the modulus
of a diagonal similitude on `N` is the product of its moduli on `N ∩ M` and on `N_P`. These
are the measure-theoretic inputs of the constant-term compatibility of Satake transforms
(Haines, Equation (3.3.2) and Corollary 3.3.2, pp. 16–17,
[Haines 2009, arXiv v3](https://arxiv.org/abs/0808.3426v3)).

## Generic constructions

For a topological group `G`:

- `levelPositiveCompacts K`: a compact open level `K` as a compact set with nonempty
  interior, used to normalize Haar measures by `Measure.haarMeasure`.
- `levelOfClosedSubgroup K H hc`: the compact open level `K ∩ H` of a closed subgroup `H`;
  `mem_levelOfClosedSubgroup_iff`.
- `normalizerConj H g`: conjugation by an element `g` of the normalizer of `H`, as a
  topological group automorphism of `H`; `normalizerConj_apply`, `normalizerConj_mul`.

## Similitude subgroups

- `UnramifiedUnitaryDatum.secondCountableTopology_units`: the unit group of the matrix
  algebra is second countable.
- `isClosed_coe_N`, `isClosed_coe_leviBorelRadical`: the radicals are closed.
- `mem_K_iff`: membership in the hyperspecial subgroup `C.K` means that the matrix and its
  inverse are integral. `parabolicLevi_mem_K`: the Levi projection of an integral parabolic
  element is integral (diagonal blocks of integral matrices are integral).
- `torus_mem_normalizer_leviBorelRadical`, `conj_mem_parabolicRadical`,
  `mem_normalizer_parabolicRadical`: diagonal similitudes normalize `N ∩ M`, and Levi
  elements normalize `N_P`.
- Instances: `C.G`, `C.N`, `N ∩ M` and `N_P` are second countable, and `C.N`, `N ∩ M`,
  `N_P` and the standard Levi are locally compact.

## Measures and moduli

- `leviBorelRadicalLevel`, `parabolicRadicalLevel`: the integral points of `N ∩ M` and of
  `N_P`.
- `leviBorelRadicalVolume`: the Haar measure on `N ∩ M` giving its integral points volume
  one.
- `leviBorelConj t`, `leviBorelModulusChar t`: conjugation by a diagonal similitude `t` on
  `N ∩ M`, and its modulus `mulEquivHaarChar`.
- `parabolicConj m`: conjugation by a Levi element `m` on `N_P`.
- `parabolicModulus_eq`, `parabolicRadicalHaar_eq`, `radicalHaar_eq` and
  `leviSatakeTransform_eq` hold by `rfl`: they express the Library's `parabolicModulus`,
  `parabolicRadicalHaar`, `radicalHaar` and `leviSatakeTransform` (module
  `Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent`) through the definitions of
  this module. In particular the Levi Satake transform integrates over the torus, against
  `leviBorelRadicalVolume`, with the half-modulus `√(leviBorelModulusChar t)`.
- Instances: `radicalHaar`, `parabolicRadicalHaar` and `leviBorelRadicalVolume` are regular
  Haar measures, and the last two are σ-finite.

## The product decomposition

- `radicalEquiv_preimage_level`: `a b` is integral exactly when `a ∈ N ∩ M` and `b ∈ N_P` are
  integral. The Levi projection of an integral `a b` is the integral element `a`, by
  `parabolicLevi_mul_radical` and `parabolicLevi_mem_K`.
- `isMulLeftInvariant_map_radicalEquiv`: the image of the product measure is left
  invariant. Left translation by `a₀ b₀` acts on pairs by
  `(a, b) ↦ (a₀ a, (a⁻¹ b₀ a) b)`. The first coordinate preserves the Haar measure on
  `N ∩ M`, and for each fixed `a` the second preserves the Haar measure on `N_P`, since
  `a⁻¹ b₀ a ∈ N_P`; so this skew product preserves the product measure
  (`MeasurePreserving.skew_product`).
- `map_radicalEquiv_prod`: the image of the product measure is `C.radicalHaar`. By the
  uniqueness of Haar measures on the second-countable group `N` (`haarMeasure_unique`), it
  suffices that both give the integral points volume one, which follows from
  `radicalEquiv_preimage_level` and `Measure.prod_prod`.
- `borelModulus_eq_mul`: `C.borelModulus t = leviBorelModulusChar t · parabolicModulus t`
  for a diagonal similitude `t`. Conjugation by `t` commutes with `radicalEquiv`, so the
  preimage of the conjugated integral points of `N` is the product of the conjugated
  integral points of `N ∩ M` and of `N_P`; comparing volumes by
  `mulEquivHaarChar_smul_preimage` gives the product formula.
