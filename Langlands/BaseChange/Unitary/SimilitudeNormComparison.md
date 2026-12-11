# The torus norm and the fixed Weyl group for unramified similitude groups

Module: `Langlands.BaseChange.Unitary.SimilitudeNormComparison`.

For a cyclic action `σ` on Borel data `B` and base Borel data `B₀`, a
`CyclicBorelAction.NormComparison B₀` (module `SimilitudeSphericalSeparation`) consists of a
torus homomorphism `norm : M → M₀` carrying the torus level into the base torus level and
invariant under `σ`, an isomorphism `fixedEquiv` of the base Weyl group with the Weyl
elements fixed by `σ`, and the compatibility
`norm (fixedEquiv w · t) = w · norm t`. This module constructs norm comparisons for an
unramified similitude datum `D`, for the full similitude groups (`D.normComparison`) and for
standard Levi subgroups extended from the base (`D.leviNormComparison`), with `norm` the
torus norm `D.torusNorm` of `SimilitudeSatake`.

## Generic part

- `weylMap f T₀ T hN hZ`: a homomorphism mapping normalizers into normalizers and
  centralizers into centralizers induces a homomorphism of relative Weyl quotients;
  `weylMap_injective` gives injectivity when the image of a normalizer element centralizes
  only if the element does.
- `weylInclusion T K hTK`: for a subgroup `K` containing `T`, the Weyl quotient of `T` in `K`
  maps injectively to that in the ambient group (`weylInclusion_injective`, with
  `subtype_mem_normalizer`, `subtype_mem_centralizer`, `mem_normalizer_comap_subtype`,
  `mem_centralizer_comap_subtype`).
- `CyclicBorelAction.fixedEquivOfHom`: an injective homomorphism of Weyl groups whose image
  is the fixed Weyl group gives the isomorphism `fixedEquiv`.
- `weylInclusion_weylMulAut`, `out_weylInclusion_mem`: the inclusion of Weyl quotients
  commutes with the induced automorphisms, and, if the torus is its own centralizer, the
  chosen representative of the image of a Weyl element of `K` lies in `K`.
- `CyclicBorelAction.NormComparison.restrict`: a norm comparison for an action
  `ofMulAut B θ …` restricts to closed subgroups `H ⊇ M` and `H₀ ⊇ M₀`, giving a norm
  comparison for `ofRestrict B H … θ …` and `B₀.restrict H₀ …`. Its Weyl identification is
  induced by a homomorphism `f : G₀ → G` that is fixed by `θ`, satisfies
  `f g ∈ H ↔ g ∈ H₀`, maps normalizers and tori compatibly and realizes the given
  identification; the hypothesis `hsurj` asks that every fixed Weyl element whose chosen
  representative lies in `H` be represented by `f n₀` with `n₀ ∈ H₀`.
- `valuation_le_one_iff_hasCompactPowers`: in a nonarchimedean local field the integers are
  the elements with relatively compact powers.

## The full similitude groups

- `coefficientExtend_integral_iff`, `ambientExtend_val_mem_order_iff`,
  `baseChange_mem_hyperspecial_iff`: scalar extension preserves and reflects integrality and
  membership in the hyperspecial subgroups, for every unramified datum (compact powers are
  preserved by continuous maps and reflected by closed embeddings).
- `orderedNorm_mem_hyperspecial`, `torusNorm_mem_hyperspecial`: the ordered norm and the torus
  norm preserve hyperspecial membership.
- `torusNorm_torusAutomorphism`: the torus norm is invariant under the generator.
- `torusNorm_conj_val`: for a base element `x` with `bc(x) t bc(x)⁻¹` in the torus,
  `N(bc(x) t bc(x)⁻¹) = x N(t) x⁻¹`, by the twisted conjugation formula for ordered norms.
- `weylBaseChange`: scalar extension on Weyl groups, through the matrix models
  `baseMatrixModel`, `upperMatrixModel` (normalizer elements are those with monomial
  components, and scalar extension preserves the support of matrix entries); it is
  injective and lands in the fixed Weyl group (`weylBaseChange_injective`,
  `weylBaseChange_mem_fixedWeyl`).
- `exists_permutation_representative`: every Weyl element has a representative whose
  components are permutation matrices; it lies in a standard Levi subgroup whenever the chosen
  representative does.
- `action_eq_self_of_mem_fixedWeyl`: if the Weyl class of such a representative is fixed by
  the generator, the representative itself is fixed, because the generator moves it by a
  diagonal element whose entries are idempotent units. By `D.action_fixed` it is then a scalar
  extension, which proves `exists_weylBaseChange_eq`: every fixed Weyl element comes from the
  base Weyl group.
- `normComparison : D.cyclicBorelAction.NormComparison D.base.principalSeriesBorel`, with
  `normComparison_norm : D.normComparison.norm = D.torusNorm`.

## Standard Levi subgroups

For a base standard Levi shape `P` and an upper shape `Q` with `Q = D.extendStandardLeviShape P`
(the equation keeps the upper shape a variable in the statements):

- `componentSource_surjective`: every base component lies under an upper component;
- `baseChange_mem_standardLevi_iff`: scalar extension maps the base standard Levi subgroup of
  `P` exactly into that of `Q`;
- `leviCyclicBorelActionOf P Q hQ`: the restricted cyclic action, with automorphism the
  restriction of `D.action` and degree `D.degree`;
- `exists_base_representative_of_mem_standardLevi`: a fixed Weyl element whose chosen
  representative lies in the upper Levi subgroup is represented by the scalar extension of an
  element of the base Levi subgroup;
- `leviNormComparison P Q hQ`, obtained from `normComparison` by
  `NormComparison.restrict`; its norm is the torus norm on the Levi tori
  (`leviNormComparison_norm_apply`).

## Provenance

Labesse (Duke Math. J. 61, 1990, Propositions 7′ and 9) compares the twisted elementary
traces on the upper group with the ordinary ones on the base group through the norm on the
diagonal torus and identifies the base Weyl group with the Weyl elements fixed by the
generator. The proofs here are the Library's own: the Weyl group is handled through matrix
models and permutation representatives, and the Levi case is reduced to the full group.
