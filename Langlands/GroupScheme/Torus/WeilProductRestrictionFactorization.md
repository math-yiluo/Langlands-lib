# Factorization of maps from Weil-restricted multiplicative groups through smaller fields

This module proves that a homomorphism from an induced torus to a torus `T`
factors through the Weil restriction of `𝔾ₘ` from a product of fields contained
in a fixed Galois splitting field of `T`. All results are over an arbitrary
field `k`. The namespace is `Langlands.GroupScheme.WeilProductRestriction`.

## Setting

`L/k` is a finite Galois extension, `E i` (`i : I`, `I` finite) are
intermediate fields of `L/k`, and `W = Res_{(∏ E i)/k} 𝔾ₘ` is
`WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, E i)`. `B` is an intermediate
field of `L/k` that is Galois over `k`, and `T` is a commutative group scheme
over `k` whose base change to `B` is a split torus. `restrictedFields E B i` is
`E i ⊓ B`, and `W''` is the Weil restriction from `∏ (E i ⊓ B)`.

## Galois theory

`exists_mem_fixingSubgroup_comp_eq A B τ τ' h`: if two `k`-embeddings
`τ, τ' : A → L` agree on `A ⊓ B`, then `τ' = g ∘ τ` for some automorphism `g` of
`L` fixing `B`. Both embeddings extend to automorphisms `σ, σ'` of `L`
(`AlgHom.liftNormal`, bijective because `L/k` is algebraic). `σ⁻¹σ'` fixes
`A ⊓ B`. The Galois correspondence (`IsGalois.intermediateFieldEquivSubgroup`,
an order isomorphism onto the dual of the subgroup lattice) gives
`Fix(A ⊓ B) = Fix(B) ⊔ Fix(A)`. `Fix(B)` is normal because `B/k` is Galois, so
`σ⁻¹σ' = n a` with `n` fixing `B` and `a` fixing `A` (`Subgroup.normal_mul`).
Then `g = σ n σ⁻¹` fixes `B`, and `σ' = g σ a` agrees with `g ∘ τ` on `A`.

## The character lattices

- `galoisRepresentation_eq_self_of_mem_fixingSubgroup`: if `T` splits over `B`,
  every automorphism of `L` fixing `B` acts trivially on the characters of
  `T_L`. The automorphism is an automorphism of `L` over `B`
  (`fixingSubgroupEquiv`); `characterLattice.galoisRepresentation_scalarExtension`
  compares its action with the action for the `B`-torus `T_B`, and that action is
  trivial on a split torus (`TrivialStarInnerTwist.galoisRepresentation_of_isSplitTorus`).
- `exists_iso_diagonalizable`: a commutative group scheme over a field whose
  underlying group is a split torus `𝔾ₘ^J` is isomorphic to
  `Diagonalizable.groupScheme L (J → ℤ)` (`Diagonalizable.splitIso`,
  `CommGroupScheme.isoOfGroupIso`).
- The characters of `W_L` are integer functions on the pairs `(i, τ)`,
  `τ : E i →ₐ[k] L` (`WeilGm.productEmbeddingCharacterEquiv`), and an
  automorphism `σ` acts by `m ↦ m(i, σ⁻¹ ∘ τ)`
  (`WeilGm.productEmbeddingCharacterEquiv_galoisRepresentation`). The same holds
  for `W''`.
- `restrictIndex` sends `(i, τ)` to `(i, τ|_{E i ⊓ B})`; `extendIndex` sends
  `(i, ρ)` to `(i, ρ̃|_{E i})` for the automorphism `ρ̃ = ρ.liftNormal L`, so that
  `restrictIndex_extendIndex` holds (`extendIndex_apply_of_mem`).
- `coefficient_eq_of_agree`: for `f : W → T` and a character `χ` of `T_L`, the
  coefficient of `f^*χ` at `(i, τ)` depends only on `τ|_{E i ⊓ B}`. By the Galois
  lemma `τ' = g ∘ τ` with `g` fixing `B`; the action formula and naturality of
  pullback (`characterLattice.galoisRepresentation_naturality`) turn the
  coefficient at `(i, g ∘ τ)` into the coefficient of the pullback of `g⁻¹ χ`,
  and `g⁻¹ χ = χ`.
- `restrictionPullback`: the additive map `X^*(W''_L) → X^*(W_L)` given by
  composing coefficient functions with `restrictIndex`; it is equivariant
  (`restrictionPullback_equivariant`).
- `extensionPullback E B f`: the additive map `X^*(T_L) → X^*(W''_L)` sending
  `χ` to the coefficients of `f^*χ` composed with `extendIndex`. It is
  equivariant by `coefficient_eq_of_agree` (`extensionPullback_equivariant`), and
  `restrictionPullback_extensionPullback` shows that the composite of the two
  maps is the pullback along `f`.

## Factorization

- **`exists_factorization E B hB f`**: every `f : W → T` is `N ≫ g` for some
  `N : W → W''` and `g : W'' → T`. `T_L`, `W_L` and `W''_L` are diagonalizable
  (`T_L` by `IsSplitTorus.baseChange_fieldTower`; `W_L` and `W''_L` by
  `WeilGm.productEmbeddingCommIso`). The finite Galois full faithfulness of the
  character functor (`multiplicativeTypeGaloisFullFaithfulness`) turns the
  equivariant maps `restrictionPullback` and `extensionPullback` into
  homomorphisms `N` and `g`, and its uniqueness clause, applied to the
  equivariant pullback along `f`, gives `N ≫ g = f`.
- `exists_weilGm_iso`: an induced torus split by `L` is isomorphic to the Weil
  restriction from a finite product of intermediate fields of `L`, indexed by a
  type in the universe of `k` (`inducedTorusWeilDecomposition`, reindexed along
  `ULift (Fin n)` with `WeilGm.commCongrIso`).
- **`exists_factorization_of_isInducedTorus`**: for an induced torus `S` split by
  `L`, every `f : S → T` factors through the Weil restriction from finitely many
  intermediate fields `D i ≤ B` of `L`.
- `isSplitTorus_of_algEquiv` and `isSplitTorus_of_le`: splitting is transported
  along an isomorphism of extensions and passes to larger intermediate fields
  (`IsSplitTorus.baseChange_fieldTower`).
- `mapWeilGmIso emb D`: for an embedding `emb : L →ₐ[k] Ω`, the Weil restriction
  from `∏ D i` is isomorphic to the one from `∏ (D i).map emb`
  (`IntermediateField.equivMap`, `WeilGm.commCongrIso`).

## Mathematical origin

In terms of character lattices, a homomorphism `Res_{E/k} 𝔾ₘ → T` corresponds
to a cocharacter `λ` of `T` defined over `E`. Since `T` splits over the Galois
field `B`, `λ` is defined over `E ∩ B`, and the homomorphism is the composite of
the norm `Res_{E/k} 𝔾ₘ → Res_{(E ∩ B)/k} 𝔾ₘ` with the homomorphism attached to
`λ` over `E ∩ B`. The module derives this from the anti-equivalence between
tori split by `L` and `Gal(L/k)`-lattices, J. S. Milne, *Algebraic Groups*
(2017), §12.g and Theorem 12.23 (printed pp. 239–240, PDF pp. 255–256),
registered as `milne-2017-algebraic-groups`, through the Library's
`multiplicativeTypeGaloisFullFaithfulness`. The homomorphism `N` is constructed
from its action on characters; the module does not identify it with the norm
map on rational points. The induced tori are those of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Definition 2.5.1, registered as
`kaletha-prasad-2023-bruhat-tits-new-approach`.
