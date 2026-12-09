# Central characters of the covered torus without root characters factor through `det`

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationDeterminantCharacter`
proves that two exceptional central characters of a Kazhdan–Patterson local covered torus differ
by a character of the determinant. Let `σ` be a central two-cocycle of `GL_r(F)` with values in
`μ_n(F)`, whose restriction to the diagonal torus is the torus pairing `torusPairing H c` of a
skew pairing `H` with radical the `n`-th powers. Let `Z` be the centre of the preimage of the
diagonal torus (`Subgroup.center (leviPreimage (singletons r) σ)`). If a continuous character
`ξ` of `Z` is trivial on the elements over the identity matrix and its root characters
`kpRootPowerCharacter σ H c n hA hσ ξ i j` at the simple roots (`j = i + 1`) are trivial, then
`ξ = ψ ∘ det` for a continuous character `ψ` of `F^×`
(`exists_continuous_character_comp_kpTorusCenterDeterminant`). Applied to the quotient of two
exceptional characters with the same restriction to the coefficients, whose root characters both
equal the absolute value of `F`, it shows that the quotient factors through the determinant.

## Declarations

Algebra and topology, for arbitrary groups:

- `exists_pow_eq_of_mem_torusScalarPowerSubgroup`: for `r ≥ 1`, a tuple in
  `torusScalarPowerSubgroup c n r` with product `1` is the `n`-th power of a tuple with
  product `1`.
- `isOpenMap_of_comp_eq_pow`: a homomorphism `f : A →* B` of topological groups, `B` abelian, is
  open if there is a continuous homomorphism `g : B →* A` with `f (g y) = y ^ e` and the
  `e`-th power map of `B` carries the neighbourhood filter of `1` onto itself
  (`PowerMapOpenAtOne B e`).
- `exists_continuous_complex_character_of_isOpenMap`: a continuous complex character of a
  topological group `A` that is trivial on the kernel of an open continuous homomorphism
  `f : A →ₜ* B` to an abelian topological group is `χ ∘ f` for a continuous complex character
  `χ` of `B`. It is `Langlands.Topology.exists_continuous_complex_character_of_open_map`
  without commutativity of `A`, by the same proof.
- `localFieldPowerMapOpenAtOne_units`: in a nonarchimedean local field `F`, the `e`-th power map
  of `F^×` has `PowerMapOpenAtOne` when `e ≠ 0` in `F`.

The covered torus, over an arbitrary field `L`:

- `leviPreimage_singletons_eq_diagonalPreimage`: the preimage of the Levi subgroup of the
  singleton block shape is the preimage of the diagonal torus.
- `exists_right_eq_of_mem_center`: an element of `Z` lies over a diagonal matrix
  `diagonalUnits t` with `t ∈ torusScalarPowerSubgroup c n r`.
- `kpTorusCenterDeterminant σ : Z →* Lˣ`, the determinant of the underlying matrix, with
  `kpTorusCenterDeterminant_apply`, and `det_diagonalUnits_eq_prod`.
- `kpTorusPowerSection_eq_of_kpRootPowerCharacter`: if the root characters of a character `ξ` of
  `Z` at the simple roots are trivial, then `ξ` takes the same value at the torus power sections
  (`kpTorusPowerSection`) of `u` and of the tuple with `∏ₖ u k` in position `0` and `1`
  elsewhere.

The local theorem, over a nonarchimedean local field `F` with `n ≠ 0` in `F`, for local
splitting data `D` of the projection, whose topology is used on the cover:

- `exists_continuous_character_comp_kpTorusCenterDeterminant`, stated above.

## Mathematical source

Kazhdan and Patterson (§I.1, pp. 57–59) describe the centre of the covered torus and the pullback
`ω^n(h) = ω(s(h^n))` through the torus section, and in §I.2 (pp. 62 and 71) the root
characters and the exceptional condition on them. In §II.2 (p. 127, Corollary II.2.6) they
realize a local exceptional representation as a local component of a global one, which needs a
global exceptional character with a prescribed local central character. The determinant
factorization proved here is the local step of that globalization; it is derived and is not
stated in the source.

## Proofs

`exists_pow_eq_of_mem_torusScalarPowerSubgroup`. Write `t i = δ · w_i^n` with
`b^n = δ^(r - 1 + 2rc)`. The product condition gives `W^n = δ^(-r)` for `W = ∏ w_i`, so
`d = W^(-(1 + 2c)) · b⁻¹` satisfies `d^n = δ`, and `u₀ i = d · w_i` has `u₀^n = t`. The product
`ζ = ∏ u₀ i` is an `n`-th root of `1`; dividing the first coordinate by `ζ` gives the tuple.

`isOpenMap_of_comp_eq_pow`. For `a ∈ A`, the neighbourhood filter of `f a` is the translate by
`f a` of the image of the neighbourhood filter of `1` under `y ↦ y ^ e`, which is the image under
`f` of the image of the neighbourhood filter of `1` under `y ↦ a · g y`; this filter is finer than
the neighbourhood filter of `a` since `g` is continuous.

`exists_continuous_complex_character_of_isOpenMap`. The character descends along the range
restriction of `f` (`MonoidHom.liftOfSurjective`); it is continuous because the range
restriction of an open continuous surjection is a quotient map; the range is an open subgroup
of `B`, and `Langlands.Topology.exists_continuous_complex_character_extension` extends the
character from it.

`localFieldPowerMapOpenAtOne_units` is `powerMapOpenAtOne_units` for the normed field structure of
a nonarchimedean local field.

`exists_right_eq_of_mem_center`. Through `torusCoverEquiv` and
`leviPreimage_singletons_eq_diagonalPreimage`, the centre of the covered torus corresponds to the
centre of `TorusCover H c`, which lies over the radical of the torus pairing
(`torusCover_center_eq`); this radical is the scalar-times-powers subgroup by
`torusRadical_eq_scalarPowerSubgroup`.

`kpTorusPowerSection_eq_of_kpRootPowerCharacter`. A trivial root character at `(k, k + 1)` says
that `θ = ξ ∘ kpTorusPowerSection` takes the same value at a single entry `x` in position `k` and
in position `k + 1`. By induction every single-entry tuple has the value of the tuple with the
same entry in position `0`. Writing `u` as the product of its single-entry tuples gives the
claim.

`exists_continuous_character_comp_kpTorusCenterDeterminant`. Since `ξ` is trivial over the
identity, it depends only on the underlying matrix. For `r = 0` the group `Z` lies over the
identity and `ψ = 1`. For `r ≥ 1`, let `f = kpTorusCenterDeterminant σ`, continuous for the
topology of `D`, and `g y = kpTorusPowerSection` of the tuple with `y` in position `0`,
continuous by `continuous_kpTorusPowerSection`. Then `f (g y) = y ^ n`, so `f` is open by
`isOpenMap_of_comp_eq_pow` and `localFieldPowerMapOpenAtOne_units`. If `det z = 1`, then `z`
lies over `diagonalUnits t` with `t` in the scalar-times-powers subgroup and `∏ t = 1`, so
`t = u ^ n` with `∏ u = 1`; hence `z` has the matrix of the torus power section of `u`, and
`ξ z = ξ(kpTorusPowerSection u)`, which by `kpTorusPowerSection_eq_of_kpRootPowerCharacter` is
the value at the section of the trivial tuple, `1`. Thus `ξ` is trivial on the kernel of `f`, and
`exists_continuous_complex_character_of_isOpenMap` gives `ψ`.
