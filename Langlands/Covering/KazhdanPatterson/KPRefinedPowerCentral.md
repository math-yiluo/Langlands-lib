# Central power tuples act through the ambient central character

The setting is the family of Kazhdan–Patterson covers `G s` of `GL_s` built from cocycles
`K s` and the determinant twist `determinantTwist H c`, with coefficients the `n`-th roots of
unity. `B` is a block shape of `r`, `S` a refinement of each block of `B`, `C = B.flatten S` the
flattened shape and `σ = G r`. `Mᵢ` is the covered Levi of `S i` inside `G (B.size i)`, and `Q`
is the subgroup of tuples in `Subgroup.pi Set.univ Mᵢ` whose block coordinates lie in the
determinant-power preimages. `φQ = fineLeviPowerMap B S K H c m hB` sends `Q` to the covered Levi
of `C`, and `ρS` is the external tensor product of genuine representations `τS i` of the `Mᵢ`,
as in `KPRefinedPowerCoinduction`.

## Coordinates of a central lift

`mem_center_of_blockCoverLift_mem_center` is stated for an arbitrary block shape `B`,
coefficient group `A` with `a ^ e = 1` for all `a`, block cocycles `κ i`, and comparison data `m`
from the block cocycle of `B` to an ambient cocycle `σ`. Let `x` be a tuple of block-cover
elements in `blockCoverPowerSubgroup B e κ H c`, that is, with block determinants that are
`e`-th powers. If the lift `blockCoverLift B κ H c σ m x` is central in the ambient cover, then
every coordinate `x i` is central in its block cover.

Proof. Fix `i` and an element `g` of the `i`-th block cover, and let `w = Pi.mulSingle i g`. By
`blockCoverLift_conj`, the lift of `w * x * w⁻¹` is the conjugate of the lift of `x` by the lift
of `w`, which is the lift of `x` because that lift is central. The map `m.toMonoidHom` is
injective (`MapData.injective`, using the injectivity of the Levi embedding), so the assembled
elements `blockAssembly B κ H c (w * x * w⁻¹)` and `blockAssembly B κ H c x` agree. Their
matrix parts agree blockwise, so `g * x i * g⁻¹` and `x i` have the same matrix part. Their
coefficient parts are the products over the blocks of the coefficients of the coordinates. All
coordinates other than the `i`-th coincide, so the `i`-th coefficients agree as well. Hence
`g * x i * g⁻¹ = x i`.

## Scalars on an external tensor product

`external_apply_eq_prod_smul` is generic. If, for a tuple `g`, every factor `ρ i (g i)` acts as
multiplication by a scalar `a i`, then `g` acts on the external tensor product
`FiniteTensor.external ρ` as multiplication by `∏ i, a i`. Both sides are linear maps out of the
tensor product that agree on pure tensors (`FiniteTensor.external_tprod` and
`MultilinearMap.map_smul_univ`).

## The compatibility of the central characters

`RefinedPowerCentralCompatible B S K H c m hB ε D τS ω` is the predicate that every power tuple
`q ∈ Q` whose image `φQ q` lies in the ambient centre `coveredLeviAmbientCenter C σ` acts on
`ρS` by the scalar `coveredLeviCenterCharacter C σ ω ⟨φQ q, _⟩`. It is, word for word, the
hypothesis `hcompat` of `exists_piRepresentation_equiv_metaplecticTensor_comp`.

`refinedExternal_apply_of_mem_coveredLeviAmbientCenter` has these hypotheses:

- characters `ωS i` of the centres of the covers `G (B.size i)`, through which those centres act
  on the `τS i` (`hτS`);
- genuine representations `X i` of the covers `G (B.size i)` on which the centres act through
  the same characters `ωS i` (`hX`);
- a metaplectic tensor product `τC` of the `X i` on the covered Levi of `B`, with central
  character `ω`, formed with the same comparison data `m` as `φQ`
  (`IsGenuineMetaplecticTensorProduct`).

Its conclusion is the statement of `RefinedPowerCentralCompatible` for a given `q`, `hq` and
vector, and `refinedPowerCentralCompatible_of_isGenuineMetaplecticTensorProduct` packages it as
`RefinedPowerCentralCompatible B S K H c m hB ε D τS ω` under the same hypotheses.

Proof. The image `φQ q` is the lift `blockCoverLift` of the underlying tuple `x` of `q`
(`fineLeviPowerMap_apply`), so by the first result every coordinate `x i` is central in
`G (B.size i)`. By `hτS` and `external_apply_eq_prod_smul`, `q` acts on `ρS` by
`∏ i, ωS i (x i)`. It remains to show that this product equals `ω` at the central lift of `x`.
The tuple `x` lies in `blockCoverPowerSubgroup`, so by `coveredLeviBlockPowerTensor_apply` and
`coveredLeviPowerEquiv_projection` the lift of `x` acts on the block power tensor of the `X i`
by the external tensor product of the `X i (x i)`. By `hX` that is multiplication by the same
product. The predicate for `τC` supplies an intertwiner `f` from the block power tensor to the
restriction of `τC` and a vector `x₀` with `f x₀ ≠ 0`, and the lift of `x` acts on `τC` by `ω`.
Applying `f` to the action of the lift on `x₀` gives `(∏ i, ωS i (x i)) • f x₀ = ω(lift) • f x₀`,
hence the two scalars are equal.

## Origin

Kaplan, Lapid and Zou prove associativity of products of genuine representations
(Proposition 5.2(4) of [KLZ]) from the associativity of the metaplectic tensor product
(Corollary 4.11 of [KLZ]). The present module is one step of a Clifford-theoretic comparison of
the metaplectic tensor product of the fine blocks with the refined Levi representations, made
through restrictions to determinant-power subgroups, after Mezo's construction [Mezo, §4]. The
Library predicate `IsGenuineMetaplecticTensorProduct` allows an arbitrary character of the
centre of each block cover, so the compatibility of central characters needed in that comparison
is derived here from the representations `X i` and `τC`. The statements and their proofs are
internal to the Library.

[KLZ]: E. Kaplan, E. Lapid, J. Zou, *Classification of irreducible representations of metaplectic
covers of the general linear group over a non-archimedean local field*, Represent. Theory 27
(2023), 1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

[Mezo]: P. Mezo, *Metaplectic tensor products for irreducible representations*, Pacific J. Math.
215 (2004), 85–96, [doi:10.2140/pjm.2004.215.85](https://doi.org/10.2140/pjm.2004.215.85).
