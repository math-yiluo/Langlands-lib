# Schematic closures with an ordered product decomposition

Module `Langlands.GroupScheme.IntegralModel.ClosureOrderedProduct`. All declarations are at
an arbitrary universe `u`.

## Statements

The first group is in namespace `Langlands.GroupScheme`. Fix a scheme `B`, a family
`Q : I → GroupScheme B` indexed by any type `I`, natural numbers `a, b`, index maps
`idx : Fin (a + (b + 1)) → I` and `τ : Fin b → I`, and a proof
`hτ : ∀ k, idx (Fin.natAdd a k.succ) = τ k`. So `∏ₖ Q (τ k)` is the final block, of
length `b`, of the product `∏ᵢ Q (idx i)`, preceded by `a + 1` further factors.

- `tailInsertion Q idx τ hτ : (∏ₖ Q (τ k)).X ⟶ (∏ᵢ Q (idx i)).X`: the morphism whose
  coordinate of index `a + 1 + k` is the `k`-th projection (transported along `hτ k`) and
  whose first `a + 1` coordinates are the unit.
- `tailProjection Q idx τ hτ : (∏ᵢ Q (idx i)).X ⟶ (∏ₖ Q (τ k)).X`: the morphism whose
  `k`-th coordinate is the projection of index `a + 1 + k`. `tailInsertion_tailProjection`
  states that it is a retraction of `tailInsertion`, and the instance
  `isImmersion_tailInsertion` that the underlying morphism of schemes of `tailInsertion` is
  an immersion.
- `tailInsertion_orderedMultiplication`: for a group scheme `G` over `B` and homomorphisms
  `φ o : Q o ⟶ G`, the composite of `tailInsertion` with the ordered multiplication
  `RelativeRoot.orderedMultiplication (fun i => φ (idx i))` is the ordered multiplication
  `RelativeRoot.orderedMultiplication (fun k => φ (τ k))` of the final block.
- `isImmersion_orderedMultiplication_tail`: if the underlying morphism of schemes of the
  ordered multiplication of the `φ (idx i)` is an immersion, so is that of the `φ (τ k)`.

For the ordered open cell of the Library, indexed by
`BruhatTits.IntegralModels.TorusRootModelFamilyData.orderedIntegralIndex aneg apos` (the
roots `aneg`, then the torus, then the roots `apos`), the hypothesis `hτ` with
`τ k = some (apos k)` is the Library lemma `orderedIntegralIndex_natAdd_succ`; so the last
statement shows that the ordered multiplication of the root factors indexed by `apos` is an
immersion whenever the open cell is.

The remaining statements are in namespace `Langlands.GroupScheme.IntegralModel`.

- `smooth_closureModel_and_exists_orderedMultiplication_iso`: let `R` be a Henselian discrete
  valuation ring with algebraically closed residue field and fraction field `K`, `G` a
  `K`-group with integral model `M`, and `jU : U ⟶ G` a homomorphism of `K`-groups whose
  underlying morphism is a closed immersion. Let `A k` (`k : Fin n`) be `K`-groups with
  homomorphisms `incl k : A k ⟶ G`, and let `eK : ∏ₖ A k ≅ U` be an isomorphism of schemes
  over `Spec K` with `eK ≫ jU` equal to the ordered multiplication of the `incl k`
  (`RelativeRoot.orderedMultiplication incl`). Let `N k` be smooth integral models of the
  `A k` and `φ k : N k ⟶ M` model morphisms extending `incl k`. Assume
  - the underlying morphism of schemes of the ordered multiplication `∏ₖ N k ⟶ M` of the
    `φ k` is an immersion, and
  - every point of `M(R)` (seen in `G(K)`) that lies in the image of `U(K)` is an ordered
    product `incl 0 (x 0) ⋯ incl (n-1) (x (n-1))` of points `x k ∈ (N k)(R)` (seen in
    `(A k)(K)`).

  Then the schematic closure `closureModel M jU` of `U` in `M` is smooth over `Spec R`, and
  there is an isomorphism `e` over `Spec R` from `∏ₖ N k` to it such that `e` followed by the
  inclusion `closureModelHom M jU` of the closure into `M` is the ordered multiplication of
  the `φ k`.
- `isUnipotent_closureModel_genericFibre`: over a Dedekind domain `R` with fraction field
  `K`, let `M` be an integral model of a `K`-group `G` and `jU : U ⟶ G` a homomorphism of
  `K`-groups whose underlying morphism is a closed immersion. If `U` is unipotent, then the
  generic fibre of the schematic closure `closureModel M jU` of `U` in `M` is unipotent.

The closure `closureModel M jU` and its inclusion depend only on `M` and `jU`, not on the
factors `A k` or on their order; so whenever the hypotheses hold for several orderings of
the factors, the ordered multiplications for all of them are isomorphisms onto the same
closed subgroup scheme of `M`.

## Mathematical origin

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Theorem 8.5.2 (printed
p. 311), literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`, asserts that for a
concave function `f` and either choice of sign, taking the factors in any order, the
multiplication `∏_{a ∈ Φ^±_nd} 𝒰_{a,x,f} → 𝒢_{x,f}` gives the same smooth closed subgroup
scheme of `𝒢_{x,f}`, with unipotent fibres. The source's proof does not spell this part
out. The first statement above derives it in the way the source proves Lemma 8.5.5
(printed p. 312), with the product of the root-group models in place of a single factor:
form the schematic closure of the generic fibre, show that the product maps to it by an
open immersion, deduce smoothness of the closure, and conclude by comparing integral points
(Lemma 2.10.9 of the source). The second hypothesis is the decomposition of the integral
points of `U(K)` that the source obtains from Proposition 7.3.12; the immersion hypothesis
holds when the ordered multiplication is the final block of an open cell of `M`, by
`isImmersion_orderedMultiplication_tail`. The unipotence statement concerns the generic
fibre; the special fibre is not treated in this module.

The tail insertion is the analogue, for a final block of factors, of the insertion of a
single factor (`factorInsertion` in
`Langlands.GroupScheme.IntegralModel.ClosedImmersionCriterion`).

## Proof

`tailInsertion`, `tailProjection` and `tailInsertion_tailProjection`. Both morphisms are
defined through the Library equivalence `RelativeRoot.finiteProductPointsEquiv` between
morphisms into a finite product and families of morphisms into its factors; the coordinates
of `tailInsertion` are given by `Fin.addCases` and `Fin.cases`, and the identifications
`Q (τ k) = Q (idx (a + 1 + k))` by `eqToHom`. The `k`-th coordinate of the composite
`tailInsertion ≫ tailProjection` is the `k`-th projection followed by two inverse `eqToHom`
transports, that is the `k`-th projection (`Fin.addCases_right`, `Fin.cases_succ`,
`eqToHom_trans`), so the composite is the identity.

`isImmersion_tailInsertion`. The composite of the underlying morphisms of `tailInsertion`
and `tailProjection` is the identity, an immersion, so the first factor is an immersion
(`IsImmersion.of_comp`).

`tailInsertion_orderedMultiplication`. By
`RelativeRoot.finiteProductPointsEquiv_symm_orderedMultiplication`, the composite is the
ordered product of the coordinates of `tailInsertion` followed by the `φ (idx i)`. Splitting
the list of length `a + (b + 1)` into its first `a` entries, the entry of index `a`, and the
last `b` entries (`List.ofFn_add`, `List.ofFn_succ`), the first `a + 1` entries are the unit
(`MonObj.one_comp`) and the last `b` are the `k`-th projections followed by `φ (τ k)`
(transporting `φ` along `hτ k`), which is the defining product of the ordered multiplication
of the `φ (τ k)`.

`isImmersion_orderedMultiplication_tail`. By `tailInsertion_orderedMultiplication`, the
ordered multiplication of the `φ (τ k)` is the immersion `tailInsertion` followed by the
ordered multiplication of the `φ (idx i)`, and immersions are stable under composition.

`smooth_closureModel_and_exists_orderedMultiplication_iso`. Write `P = ∏ₖ N k`, `C` for the
closure and `c : C ⟶ M` for its inclusion, a closed immersion by
`closureModelHom_isSchematicClosure`. The product `P` is smooth
(`RootFactorCell.smooth_finiteProduct`) and affine over `Spec R`
(`OrderedIntegralOpenCell.prop_finiteProduct_hom`), and `C` is affine.

1. *Generic fibres.* The generic fibre of `P` is identified with `∏ₖ A k`
   (`RelativeRoot.finiteProductBaseChangeIso` and the generic identifications of the
   `N k`), hence with `U` by `eK` and with the generic fibre of `C` by the generic
   identification of the closure; call this isomorphism `ψK`. Since the ordered
   multiplication commutes with base change (`RelativeRoot.orderedMultiplication_baseChange`)
   and with the generic identifications (`RelativeRoot.orderedMultiplication_map`, applied
   to the compatibility squares of the `φ k`), the generic fibre of the ordered
   multiplication `g : P ⟶ M` is `ψK` followed by the generic fibre of `c`.
2. *Factorization through the closure.* Through the adjunction between base change and
   composition with `Spec K ⟶ Spec R` (`Over.mapPullbackAdj`), the counit
   `pP : P_K ⟶ P` is the projection of the fibre product, which is scheme-theoretically
   dominant, and `ψK` corresponds to a morphism `h : P_K ⟶ C` with `pP ≫ g = h ≫ c`. The
   Library lemma `exists_over_factor_of_schematic_precomp` gives `a : P ⟶ C` over `Spec R`
   with `a ≫ c = g`. The generic fibre of `a` is `ψK`, as checked after composing with the
   generic fibre of the monomorphism `c`, so it is an isomorphism.
3. *Integral points.* Let `y` be an `R`-point of `C`. Its image in `M(R)` lies in the image
   of `U(K)` (`integralPointMap_naturality` for `c`), so by the second hypothesis it is the
   ordered product of points `x k ∈ (N k)(R)`. The point of `P` with coordinates `x k`
   (`RelativeRoot.finiteProductPointsEquiv`) is mapped by `g` to that ordered product
   (`finiteProductPointsEquiv_symm_orderedMultiplication`, `integralPointMap_naturality`
   for the `φ k`); since `c` is a monomorphism and `M.integralPointMap` is injective, it is
   mapped by `a` to `y`.
4. The scheme form of Kaletha–Prasad Lemma 8.5.5,
   `isIso_and_smooth_of_isImmersion_comp` (module
   `Langlands.GroupScheme.IntegralModel.ClosedImmersionCriterion`), applied to `a` and `c`
   (`a ≫ c = g` is an immersion), shows that `a` is an isomorphism and that `C` is smooth.
   The isomorphism `e` is `a`.

`isUnipotent_closureModel_genericFibre`. The generic fibre of the closure is isomorphic to
`U` as a group (its generic identification `genericIso`), and unipotence is invariant under
isomorphism (`IsUnipotent.of_iso`).
