# Fixed classes of unramified Lie lattices come from the base field

Let `𝒢` be any integral model of an affine group `G` locally of finite type
over a nonarchimedean local field `F`. A class of `Lie(G_K) / Lie(𝒢_{𝒪_K})`
fixed by `Gal(K/F)` contains the base change of an element of `Lie(G)`. This
supplies the Lie-algebra fixed representatives used at the end of the proof
of Theorem 13.5.1 of Kaletha–Prasad (KP). There the descent of the full
filtration quotient calls for vanishing of the first cohomology of the lower
Lie lattice, and the final cohomology calculation refers to the Lie algebra
of the special fibre. The formal proof obtains the representatives
directly from `MaximalUnramified.exists_add_fixed_of_unitSquare_scaling`
(module `Langlands.Geometry.Building.UnramifiedAdditiveCosetDescent`).

## Setting

`F` is a nonarchimedean local field, `K = F^ur` its maximal unramified extension
(`inertiaFixedField F`) with ring of integers `𝒪_K` (`fixedFieldIntegers F`),
`G` an affine group scheme over `F` with base change `G_K`, and
`M : IntegralModel 𝒪[F] F G` an integral model `𝒢`. The module equips `𝒪_K`
with its `𝒪[F]`-algebra structure from the valuation extension, as the module
`Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent` does.

## Definitions

- `Geometry.Building.unramifiedGenericLieConjugate F G σ` is the additive
  automorphism of `Lie(G_K)` (`GenericLie 𝒪_K G_K`) by which `σ ∈ Aut(K/F)`
  acts through the coefficients. It is the Library's semilinear
  Galois map `Lie.baseChangeGaloisEquiv F K G σ` (module
  `Langlands.GroupScheme.Lie.WeightSupportGalois`) read on `GenericLie` through
  `GenericLie.equiv`. This is the action `conjLie` of
  `MinimalCongruentCentralizerUnramifiedIsomorphismStatement` when `G` is
  instantiated with the centralizer.
- `Geometry.Building.unramifiedGenericLieKernel F G` is the additive isomorphism
  of `Lie(G_K)` with the Lie kernel of `G` with coefficients in `K`, the pullback
  comparison `Lie.kernelBaseChangeLinearEquiv F K G K` after `GenericLie.equiv`.
- For `G` locally of finite type, `Geometry.Building.unramifiedGenericLieCoordinates F G`
  gives `K`-coordinates `Lie(G_K) ≃+ (Fin n → K)` with `n = dim_F Lie(G)`.
  This composes the Lie kernel comparison with `Lie.finiteCoordinates G` at
  `K`. [Scalar extension coordinates](../../GroupScheme/Lie/ScalarExtensionCoordinates.md)

## Results

The lemmas in `Langlands.Geometry.Building` compare the three Lie algebra
presentations.

- `unramifiedGenericLieKernel_conjugate` identifies the action of `σ` under
  the Lie kernel comparison with coefficient change `lieKernelMapLinear G σ`.
  The identity acts trivially and `σ τ` acts as `σ` after `τ` by
  `unramifiedGenericLieConjugate_one` and `unramifiedGenericLieConjugate_mul`.
- `unramifiedGenericLieConjugate_baseChangeMap` shows that base changes
  `GenericLie.baseChangeMap 𝒪[F] 𝒪_K K G Z` of vectors `Z ∈ Lie(G)` are fixed,
  by `Lie.lieKernelMapLinear_base_fixed`.
- `exists_baseChangeMap_eq_of_unramifiedGenericLieConjugate_fixed` shows the
  converse for `G` locally of finite type, by effective Galois descent
  `Lie.exists_lieKernelMapLinear_eq_of_fixed` (module
  `Langlands.GroupScheme.Lie.GaloisFixedDescent`).
- `unramifiedGenericLieCoordinates_smul` and
  `unramifiedGenericLieCoordinates_conjugate` show that the coordinates are
  `K`-linear and that `σ` acts on them coordinatewise, by naturality of
  `Lie.finiteCoordinates`.

The lemmas in `Langlands.GroupScheme.IntegralModel` concern the lattice
inside the generic Lie algebra.

- `unramifiedGenericLieConjugate_mem_lieLattice` proves that the Lie lattice
  `Lie(𝒢_{𝒪_K})` of `M.baseChangeUnramified` is stable under every
  `unramifiedGenericLieConjugate F G σ` for any integral model `M`.
- `exists_mem_lieLattice_coordinates_eq_unitSquare_smul` shows that for
  `c ∈ Kˣ` of multiplicative valuation one and `x ∈ Lie(𝒢_{𝒪_K})`, the
  vector `c² x` lies in `Lie(𝒢_{𝒪_K})` and has coordinates `c²` times those
  of `x`.
- `exists_mem_baseChangeUnramified_lieLattice_add_eq_baseChangeMap` (**main
  theorem**) applies to any integral model `M` with `G` locally of finite
  type over `F`. If
  `X ∈ Lie(G_K)` satisfies `σ X - X ∈ Lie(𝒢_{𝒪_K})` for every `σ ∈ Aut(K/F)`,
  then there are `Y ∈ Lie(𝒢_{𝒪_K})` and `Z ∈ Lie(G)` with
  `GenericLie.baseChangeMap 𝒪[F] 𝒪_K K G Z = X + Y`.

## Proofs

**Galois stability.** A vector of the lattice `Lie(𝒢_{𝒪_K})` is `lieMap W`
for some `W` in the Lie module of the model `M.baseChangeUnramified` over
`𝒪_K` (`IntegralModel.mem_lieLattice`). The automorphism `σ` restricts to an
automorphism `σ_𝒪` of `𝒪_K` over `𝒪[F]` (`fixedFieldIntegerAlgAut`) compatible
with `σ` on `K`. The module
`Langlands.GroupScheme.IntegralModel.LieCoefficientConjugation` provides the
conjugate `M.coefficientConjugateLie 𝒪_K K σ_𝒪 W` of `W` and the identity
`M.lieMap_coefficientConjugateLie`, which says that its image in `Lie(G_K)` is
`σ` applied to `lieMap W`. So `σ (lieMap W)` lies in the lattice.

**Scaling.** A unit `c` of valuation one has `c² ∈ 𝒪_K`, the lattice is an
`𝒪_K`-submodule, and the coordinates are `K`-linear.

**Main theorem.** The data `V = Lie(G_K)`, the action
`σ ↦ unramifiedGenericLieConjugate F G σ` (with its unit and composition laws),
the stable subgroup `B = Lie(𝒢_{𝒪_K})`, the injective semilinear coordinates
`unramifiedGenericLieCoordinates F G` and the scaling lemma are exactly the
hypotheses of `MaximalUnramified.exists_add_fixed_of_unitSquare_scaling`. That
lemma gives `Y ∈ B` with `X + Y` fixed by every `σ`, and
`exists_baseChangeMap_eq_of_unramifiedGenericLieConjugate_fixed` writes `X + Y`
as the base change of some `Z ∈ Lie(G)`.

## Implementation notes

The module sets `synthInstance.maxHeartbeats 200000` for instance search on
`GenericLie` of base-changed group schemes. The two algebra instances on
`𝒪_K` are local and private, as in `UnramifiedModelDescent`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), proof of
Theorem 13.5.1, printed p. 476 (PDF p. 507), identifies the fixed classes of
the Lie filtration quotient with the base-field quotient. The coefficient
action here is the existing semilinear action on `Lie(G_K)` transported to
the generic Lie algebra used for integral models. The fixed representative
theorem specializes additive coset descent to the Lie lattice of such a
model. Registered source `kaletha-prasad-2023-bruhat-tits-new-approach`,
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
