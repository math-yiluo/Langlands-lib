# Galois descent of a conjugation between maximal tori

Module `Langlands.Endoscopy.TransferFactor.TorusConjugationDescent`.

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), proof of
Theorem 3.7.A (pp. 28–29): two admissible embeddings `T_H → T` and `T_H → T'` differ by an inner
automorphism `Int(x)`, and this conjugation restricts to an isomorphism `T → T'` that is defined
over `F`. This module proves the descent part of that argument. Let `x ∈ G(K)` conjugate the
`K`-points of `T` onto those of `T'`, and suppose that `x⁻¹ σ(x)` lies in `T(K)` for every
`σ ∈ Aut(K/F)`. Then `Int(x)` gives an isomorphism of `F`-group schemes `T ≅ T'`.

Throughout, `F` is a field, `K` a separable closure of `F` (`IsSepClosure F K`), and `G` an affine
smooth group scheme over `F`. `i : T → G` and `i' : T' → G` are maximal tori over `F`
(`IsMaximalTorus`). `T(K)` denotes `affinePoints T.toGrp (CommAlgCat.of F K)`, and `i` on points
is `affinePointsTarget`.

## Points

- `basePoints_eq_baseChangeCoeffEquiv'`: the comparison `basePoints` from rational points of
  `G_K` to `K`-points of `G` agrees with `GaloisPointComparison.baseChangeCoeffEquiv`.
- `basePoints_descentBasePoint`: under `basePoints`, transporting a `K`-point of `G_K` along
  `Spec σ` and the canonical descent isomorphism (`descentBasePoint` for `galoisBaseMap F K σ`)
  gives the Galois conjugate `GaloisPoint.conjugate F K G σ`.
- `basePoints_comp_baseChange_groupHom`: `basePoints` carries the base change of a homomorphism
  `f : T → T'` of commutative group schemes to the map `f` induces on `K`-points.

## Two auxiliary facts

- `cancel_mono_groupHom`: a homomorphism `i` of group schemes whose underlying morphism is a
  monomorphism can be cancelled on the right.
- `inclusion_innerIso_mul`: for `τ` a point of a commutative `T` and `i : T → G`, conjugation by
  `g · i(τ)` restricts to `T` as conjugation by `g`. This holds because `Int(i(τ))` is trivial on
  `T` (`FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm`).

## Descent of the conjugation

`exists_iso_baseChange_comp_eq` is the scheme-level statement. Let `g` be a `K`-point of `G_K`
with image `x ∈ G(K)`. Suppose that:

- `i'(T'(K)) ⊆ x i(T(K)) x⁻¹`;
- for every `σ ∈ Aut(K/F)`, the transport of `g` by `σ` is `g · i_K(τ)` for some point `τ` of
  `T_K`.

Then there is an isomorphism `φ : T ≅ T'` over `F` with `i'_K ∘ φ_K = Int(g) ∘ i_K`.

Proof:

1. Since `K` is separably closed, `range_baseChange_eq_conj` (module `ChoiceCentralizerProof`)
   turns the inclusion of `K`-points into an equality of subgroup functors of `G_K`: the range of
   `i'_K` equals the range of `Int(g) ∘ i_K`.
2. Both maps are closed immersions (base change of a maximal torus, `maximalTorusBaseChange`, and
   composition with an isomorphism), so both represent this subgroup functor.
   `SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy` gives an isomorphism `e : T_K ≅ T'_K`
   with `e ≫ i'_K = i_K ≫ Int(g)`.
3. `e` commutes with the descent isomorphisms of `T` and `T'` for every `σ`. This is checked after
   composing with the monomorphism `i'_K` (`cancel_mono_groupHom`). Transporting `e ≫ i'_K` along
   `σ` replaces `g` by its transport (`descent_conjugate_inclusion`, module
   `GroupScheme/Torus/FrobeniusConjugate`). That transport is `g · i_K(τ)` by hypothesis, and on
   `T` conjugation by it equals conjugation by `g` (`inclusion_innerIso_mul`).
4. `T` and `T'` are affine, being tori. `Descent.GaloisHom.iso` descends `e` to an isomorphism
   `φ : T ≅ T'` over `F` with `φ_K = e` (`Descent.GaloisHom.baseChange_iso_hom`).

`exists_iso_of_conj` is the same result stated on `K`-points. Let `x ∈ G(K)` with
`i'(T'(K)) ⊆ x i(T(K)) x⁻¹` and `x⁻¹ σ(x) ∈ i(T(K))` for every `σ`. Then there is an isomorphism
`φ : T ≅ T'` over `F` with `i'(φ(t)) = x i(t) x⁻¹` for every `t ∈ T(K)`. The proof applies
`exists_iso_baseChange_comp_eq` to the `K`-point of `G_K` corresponding to `x` under `basePoints`.
The Galois hypothesis is converted with `basePoints_descentBasePoint`, and the scheme identity is
read on `K`-points with `basePoints_comp_baseChange_innerIso`, `basePoints_comp_baseChange` and
`basePoints_comp_baseChange_groupHom`.

`exists_iso_comp_eq_of_le` is the case `x = 1`. If `i'(T'(K)) ⊆ i(T(K))`, then `i' ∘ φ = i` for
an isomorphism `φ : T ≅ T'` over `F`. The identity over `K` descends to one over `F` because base
change along `F → K` is faithful (`GaloisCocharacterDescent.faithful_algebraPullback`).

## Relation to LS

In LS, `T → T'` is defined over `F` because `Int(x)` carries the `F`-structure of `T` to that of
`T'`: for `σ ∈ Γ`, `x⁻¹ σ(x)` lies in `T` and acts trivially on it. Here the same condition is
used as a Galois-descent datum for the isomorphism `T_K ≅ T'_K` over `K`. That isomorphism comes
from the equality of the subgroup functors cut out by `i'_K` and `Int(x) ∘ i_K`, not from
conjugating points.
