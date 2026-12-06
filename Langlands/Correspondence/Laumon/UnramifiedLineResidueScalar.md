# The residue automorphism acts on the trivialized unramified line by the character

Module `Langlands.Correspondence.Laumon.UnramifiedLineResidueScalar`, namespace
`Langlands.Henniart.Laumon`.

## Statement

`unramifiedLineResidueScalar : UnramifiedLineResidueScalarStatement` proves the statement of the
module `Langlands.Correspondence.Laumon.UnramifiedLineGeometricPointStatement`: for every finite
field `k`, prime `ℓ`, unramified `ℓ`-adic character `χ` of `Gal(K^sep/K)`, `K = k((t))`,
`σ' ∈ Gal(K^sep/K)` and trivialization
`T : La^*(unramifiedLineComplex ℓ χ) ≅ 𝟙` of the pullback of the unramified line along
`a : Spec k̄ ⟶ Spec k`, the endomorphism

`pullbackTransportScalar (ℚ̄_ℓ) (strictResidueGalois_spec_comp_baseHom (completionRestriction k σ')) T`

of the unit acts on the degree-zero cohomology of the stalk complex as multiplication by
`χ(σ')`. Sources: Laumon (1987), (2.1.2) and Remarque (2.1.2.1) (a `ℚ̄_ℓ`-sheaf on a field is the
Galois module of its fibre at a geometric point) and (2.5.2), printed p. 165; Henniart (1988),
§4.3.

## Proof

The lemma `homologyFunctor_zero_map_pointComplexMap_pullbackTransportScalar` (module
`Langlands.Correspondence.Laumon.UnramifiedLineResidueScalarProof`) is applied with

- `Λ = ℚ̄_ℓ` (`Profinite.padicAlgClRingObj ℓ`), `F = k̄`, `a = constRingHom ℓ (χ(σ'))`,
  `h = strictResidueGalois_spec_comp_baseHom (completionRestriction k σ')`;
- `M` the condensed model of the unramified line and `V = unramifiedLineComplex ℓ χ`, which is
  `M[0]` by definition (`rfl`);
- the residue section lemma `upperStarSectionMap_strictResidueGalois`: pulling back any
  isomorphism `w : 𝟙 ⟶ a^* M` along `Spec τ` multiplies it by `scalarEndRingHom ℓ (Spec k̄) χ(σ')`;
- `scalarEndRingHom_asHom_eq_regularEndRingHom`: that scalar is the multiplication by the constant
  global section `χ(σ')` of the regular module.

The proposition of this application and the body of `UnramifiedLineResidueScalarStatement` are
the same expression except at proofs: the statement's definition abstracts its proof subterms
into auxiliary constants, while the lemma carries them inline. A direct `exact` would make the
elaborator compare these subterms by unfolding the derived-category constructions around them.
The tactic `exact_mod_proofs_lenient` (module `Langlands.Tactic.ExactModProofsLenient`) instead
closes the goal by a cast along `Eq.refl` of an auxiliary motive in the differing proofs, which
the kernel checks.
