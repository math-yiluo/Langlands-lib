# Sheaves attached to representations through Galois covers, and induction

Let `c` be a finite étale Galois cover of a scheme `V` with finite group `P`, `R` a commutative
ring and `N` a representation of `P` over `R`. weil-conjectures's
`FiniteRingTorsorAssociatedModule` attaches to `N` the étale sheaf of `R`-modules
`c.associatedModuleFunctorOver R N` on `V`. It is the sheafification of the presheaf
`c.equivariantModulePresheafOver R N`, whose sections over an étale `V`-scheme `W` are the locally
constant maps `s : W ×_V c.P → N` with `s (g • x) = g • s x` for `g ∈ P`.

This module proves two things about these sheaves:

- the presheaf is already a sheaf for the small étale topology;
- the sheaf attached to an induced representation `Ind_H^Q N` is a direct image
  (`inductionSheafIso`).

The second is the identification of an induced representation with a direct image in Raynaud's
proof of the Euler–Poincaré formula (Raynaud 1965, §4, p. 137).
[`GaloisCoverInductionProof`](GaloisCoverInductionProof.md) uses it to prove
`GaloisCoverInductionStatement`.

## Section spaces

`c.sectionSpace W` is the total space `W ×_V c.P` above an étale `V`-scheme `W`. `P` acts on it
by `c.sectionAction W`, and a morphism `W ⟶ W'` induces `c.sectionRestriction`.

- `sectionAction_comp_sectionRestriction`: the action commutes with restriction. Both sides are
  checked on the two pullback projections.
- `sectionAction_one`, `sectionAction_mul` and their `_apply` forms: `sectionAction` is a left
  action, by the axioms `one_smul` and `mul_smul` of the cover.

## The presheaf of equivariant sections is a sheaf

- `continuousFunctionPresheaf c M`: the presheaf `W ↦ C(c.sectionSpace W, M)` for a topological
  abelian group `M`. It is the base change functor along `c.π` followed by weil-conjectures's
  sheaf of continuous functions `Scheme.Etale.continuousMapSheaf c.P M`.
- `continuousFunctionPresheaf_isSheaf`: this presheaf is a sheaf, because base change along `c.π`
  is continuous for the small étale topologies (`AlgebraicGeometry.Etale.isContinuous_overPullback`)
  and the composite of a continuous functor with a sheaf is a sheaf.
- `equivarianceSubfunctorOver R N`: the subfunctor of equivariant continuous functions.
- `equivarianceSubfunctorOver_isSheaf`: if `N` carries the discrete topology, this subfunctor is a
  sheaf. By `Subfunctor.isSheaf_iff` it suffices to show that a continuous function that is
  equivariant on the members of a covering sieve is equivariant. For `g ∈ P`, the two functions
  `x ↦ s (g • x)` and `x ↦ g • s x` agree on every member of the sieve, by
  `sectionAction_comp_sectionRestriction`. Separatedness of `continuousFunctionPresheaf` then
  makes them equal.
- `equivariantModulePresheafOver_isSheaf`: `c.equivariantModulePresheafOver R N` is a sheaf of
  `R`-modules. Give `N` the discrete topology. A map to a discrete space is locally constant if and
  only if it is continuous, so after forgetting to types the presheaf is isomorphic to the
  subfunctor above. Sheafness can be checked after the forgetful functor from `R`-modules, which
  preserves and reflects limits.
- `equivariantModuleSheafOver R N`: the presheaf as a sheaf.
- `associatedModuleFunctorOverObjIso`: `equivariantModuleSheafOver R N` is isomorphic to
  `(c.associatedModuleFunctorOver R).obj N`. A sheaf is isomorphic to its sheafification
  (`sheafificationIso`).

## Induction and direct image

Data and hypotheses:

- `c` is a Galois cover of `U` with finite group `Q`, and `H ≤ Q` is a subgroup.
- `g : V ⟶ U` is a morphism of schemes, and `c'` is a Galois cover of `V` with group `H`.
- `e : c'.P ≅ c.P` is an isomorphism of total spaces with
  - `he : e.hom ≫ c.π = c'.π ≫ g`, compatibility with the projections to `U`;
  - `hsmul : c'.smul h ≫ e.hom = e.hom ≫ c.smul h` for `h ∈ H`, compatibility with the actions.

For `W` étale over `U`, `baseChange g W` is the étale `V`-scheme `W ×_U V`.

- `inductionSpaceHom` and `inductionSpaceInv`: the isomorphism
  `φ : (W ×_U V) ×_V c'.P ≅ W ×_U c.P` induced by `e`, as a morphism and its inverse
  (`inductionSpaceHom_inv`, `inductionSpaceInv_hom`). `inductionSpaceHom` is built from `he`.
- `sectionAction_comp_inductionSpaceHom`: `φ` is `H`-equivariant, by `hsmul`.
  `inductionSpaceInv_sectionAction_apply` is the equivariance of `φ⁻¹`.
- `sectionRestriction_comp_inductionSpaceHom`: `φ` is natural in `W`.
- `coindSectionsToSections`: an equivariant section `s` over `W` with values in the coinduced
  representation `Coind_H^Q N` (`Rep.coind H.subtype N`, functions `f : Q → N` with
  `f (h q) = h • f q`) gives the section `y ↦ s (φ y) 1` of `c'`. Its `H`-equivariance follows from
  the equivariance of `φ` and of `s`, and from `f (1 · h) = h • f 1` for `f` in `Coind_H^Q N`.
- `sectionsToCoindSections`: an `H`-equivariant section `t` of `c'` over `W ×_U V` gives
  `x ↦ (q ↦ t (φ⁻¹ (q • x)))`. The function `q ↦ t (φ⁻¹ (q • x))` lies in `Coind_H^Q N` by the
  equivariance of `φ⁻¹` and of `t`. The section is locally constant because `Q` is finite, and it
  is `Q`-equivariant because `sectionAction` is an action.
- `coindSectionsEquiv`: the two maps are mutually inverse `R`-linear maps.
- `coindPresheafIso`: these isomorphisms are natural in `W`, by
  `inductionSpaceHom_sectionRestriction_apply`. This is an isomorphism of presheaves of
  `R`-modules on the small étale site of `U`, from `c.equivariantModulePresheafOver R (Coind N)` to
  the base change functor along `g` followed by `c'.equivariantModulePresheafOver R N`.
- `inductionSheafIso`: the isomorphism
  `(c.associatedModuleFunctorOver R).obj (Ind_H^Q N) ≅ (Etale.lowerStar _ g).obj
  ((c'.associatedModuleFunctorOver R).obj N)`. It is the composite of four isomorphisms:
  1. `Ind_H^Q N ≅ Coind_H^Q N` (`Rep.indCoindIso`; `H` has finite index in the finite group `Q`);
  2. the sheafification of `coindPresheafIso`;
  3. the inverse of `sheafificationIso` for the direct image of `equivariantModuleSheafOver R N`.
     weil-conjectures's direct image `AlgebraicGeometry.Etale.lowerStar` is precomposition with
     the base change functor along `g`, so the target of `coindPresheafIso` is the underlying
     presheaf of this direct image, which is a sheaf;
  4. the direct image of `associatedModuleFunctorOverObjIso`.

## Provenance

The lemma `sectionAction_comp_sectionRestriction` and the section `Sheaf` are adapted from
weil-conjectures (commit `a25955cde4f85f67bef3149a6efc3efe20c22132`), file
`WeilConjectures/ConstructibleSheaf/TorsorEquivariantModuleIsSheaf.lean`, SHA-256
`c7462be81774f2c581546efb46fa4a8662e84a0968c288e6643db0b66ec65518`, Copyright (c) 2026 Bin Wu,
Apache License 2.0 (`licenses/WeilConjectures/LICENSE`). The modification notice is in the header
of the Lean file. In the source the auxiliary declarations (`restriction_action`,
`functionPresheaf`, `functionPresheaf_isSheaf`, `equivarianceSubfunctor`,
`equivarianceSubfunctor_isSheaf`) are private, and the public theorem
`Scheme.GaloisCover.equivariantModulePresheaf_isSheaf` is stated only for the coefficients
`ZMod ℓ`, with scalars restricted along `ULift.ringEquiv`. The adaptation proves the corresponding
sheaf property for any commutative coefficient ring `R : Type (u + 1)`, for the presheaf
`equivariantModulePresheafOver R N`. The section `SectionSpace` apart from that lemma, and the
section `Induction`, are new.

Source: M. Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
abéliennes*, Séminaire Bourbaki 286 (1965), §4, p. 137. Raynaud identifies the sheaf defined by a
module induced from `H` with `f_* A'`, where `f : C' → C` is the normalization of `C` in the field
of invariants of `H`.
