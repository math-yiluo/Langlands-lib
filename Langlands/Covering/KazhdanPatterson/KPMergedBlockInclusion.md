# The inclusion of one block cover into a covered Levi

Setting: `F` is a field, `B` a block shape of `r` with a refinement `S`
(`Geometric.BlockRefinement`), `σ` a central 2-cocycle on `GL_r(F)` with values in the
`n`-th roots of unity, `κ i` central 2-cocycles on the blocks, `H` a pairing
`Fˣ →* Fˣ →* μ_n` and `c ∈ ℤ`. The comparison `m` is a map of extensions from the block
Levi cocycle `blockLeviCocycle B κ H c` to `σ` over the identity of `μ_n` and the Levi
embedding of `B`. `j` is a block of `B`. The Library's `coveredLeviBlockInclusion` maps
the twisted cover `twistedBlockCocycle B κ H c j` of block `j` into the covered Levi
`leviPreimage B σ`. The flattened shape `B.flatten S` refines `B` by the inner shapes
`S i`.

## Declarations

- `projection_coveredLeviBlockInclusion`,
  `coveredLeviBlockProjection_coveredLeviBlockInclusion`: the image of a block element
  projects to the block-diagonal matrix with that single block, both in `GL_r(F)` and
  in block coordinates.
- `coveredLeviBlockInclusion_eq_blockCoverLift`: the inclusion of block `j` is the
  Library's `blockCoverLift` of the tuple with that single nontrivial entry.
- `mem_refinedLevi_of_blockProjection`: an element of the coarse covered Levi whose
  blocks lie in the Levis of the inner shapes lies in the flattened covered Levi.
- `coveredLeviBlockInclusion_mem_refinedLevi`: the inclusion of block `j` carries the
  covered Levi of `S j` into the flattened covered Levi.
- `coveredLeviBlockInclusion_mem_parabolic_iff`: the image of a block element lies in
  the parabolic of `B.flatten S` exactly when its projection lies in the parabolic of
  `S j`.
- `exists_refinedLevi_mul_coveredLeviBlockInclusion`: if every block other than `j` is
  unrefined (`(S i).length = 1` for `i ≠ j`), every element of the coarse covered Levi
  is an element of the flattened covered Levi times the image of an element of the cover
  of block `j`. The proof writes `x` as the image of an element `z` of the block model
  under the surjective comparison homomorphism and splits `z = w · t(b)`, where `b` is
  block `j` of `z` with trivial coefficient and `t` is the block inclusion of the model.
  Then `w` has trivial block `j`, and its other blocks lie in the Levis of the unrefined
  inner shapes, which are the whole block groups.
- `commute_twistedBlockInclusion_of_power_blocks`,
  `commute_blockCoverLift_coveredLeviBlockInclusion`: when every coefficient satisfies
  `a ^ e = 1`, a tuple of covered blocks whose determinants are `e`-th powers and whose
  block `j` is trivial commutes with the image of every element of the cover of block
  `j`. The torus pairing of an `e`-th power with any unit is trivial, so the block Levi
  cocycle is symmetric on such pairs.
- `coveredLeviBlockInclusion_mem_refinedCoveredRadical`: for `hn : (n : F) ≠ 0` and
  `hA` (every coefficient is killed by `n`), the inclusion of block `j` carries the
  lifted unipotent radical of `S j` (`blockRadicalSection`) into the Library's covered
  relative radical `refinedCoveredRadical B S n hn hA σ`.

In the remaining declarations `F` is a nonarchimedean local field with splitting data `D`
for `σ` and `Dᵢ i` for the block covers, `T` is the covered parabolic triple
`kpParabolicTriple` of `B.flatten S` and `Tⱼ` that of `S j` in the cover of block `j`.

- `coveredLeviBlockInclusion_mem_refinedCoveredRadical_of_mem`: the inclusion carries the
  covered radical of `Tⱼ` into the covered relative radical.
- `refinedCoveredProjection_coveredLeviBlockInclusion`: the Levi projection of the
  Library's `refinedCoveredDecomposition` at the image of an element `q` of the covered
  parabolic of `Tⱼ` is the image of the Levi projection of `q` in `Tⱼ`.
- `refinedCoveredHalfCharacter_coveredLeviBlockInclusion`: the positive half modulus of
  the flattened covered Levi on the covered relative radical, at the image of an element
  `x` of the covered Levi of `S j`, equals the positive half modulus of `Tⱼ` at `x`. This
  is the Library's `refinedCoveredInverseHalfCharacter_blockCoverLift` (relative modulus
  as the product of block moduli) for the tuple with single entry `x`.

## Origin

Kaplan, Lapid and Zou, §4.2 (doi:10.1090/ert/659), describe the cover of
`G_γ ∩ H_β` inside the cover of `G_β` through the block inclusions. These statements
are the compatibilities of one block inclusion with the parabolic, Levi, radical and
modulus of a refinement that only refines block `j`.
