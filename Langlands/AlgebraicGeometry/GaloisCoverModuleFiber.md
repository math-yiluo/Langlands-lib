# Fibres of the étale sheaf associated with a representation of a Galois group

## Setting

Let `V` be a scheme and `c` a Galois cover of `V` with finite group `P`, in the sense of
weil-conjectures' `AlgebraicGeometry.Scheme.GaloisCover` (indexed by `ULift P`): a finite étale
surjection `π : P ⟶ V` (the total space is also written `P`) with an action of `P` by
`V`-automorphisms `c.smul` such that `∐_{g ∈ P} P ⟶ P ×_V P`, with `g`-th component
`x ↦ (g • x, x)`, is an isomorphism (`isIso_sigmaDesc`). Let `Λ` be a commutative ring (in
`Type (u + 1)`) and `N` a `Λ`-linear representation of `P`.

For an étale `V`-scheme `W`, weil-conjectures defines the total space `W ×_V P`
(`sectionSpace`), the action of `P` on it (`sectionAction`), and the `Λ`-module
`equivariantSectionsOver Λ N W` of locally constant maps `z : W ×_V P → N` with
`z (g • y) = ρ g (z y)`. These form the presheaf `c.equivariantModulePresheafOver Λ N` on the
small étale site of `V`, whose sheafification is the associated module sheaf
`(c.associatedModuleFunctorOver Λ).obj N`. This module computes the fibres of that presheaf at
geometric points and proves that the associated sheaf is finite locally constant.

## Evaluation of germs

Fix a separably closed field `Ω`, a geometric point `s : Spec Ω ⟶ V` and a point
`p₀ : Spec Ω ⟶ P` above it (`hp₀ : p₀ ≫ π = s`). A point of the étale neighbourhood fibre
functor of `s` at `W` is a `V`-morphism `w : Spec Ω ⟶ W`.

- `sectionAction_mul'`, `sectionAction_one'`, `sectionAction_fst`, `sectionAction_snd`: the
  action on `W ×_V P` is a left action, and acts through the second factor.
- `sectionPoint`: the point `(w, p₀) : Spec Ω ⟶ W ×_V P`.
- `sectionEval`: the `Λ`-linear map `z ↦ z (w, p₀)` from sections over `W` to `N`;
  `sectionEval_naturality`: it is compatible with restriction along morphisms of pointed étale
  neighbourhoods.
- `fiberEval`: hence a `Λ`-linear map from the fibre at `s` of the presheaf to `N`
  (Mathlib's `Point.presheafFiberDesc`), sending the germ of `z` at `(W, w)` to `z (w, p₀)`
  (`toPresheafFiber_fiberEval`).
- `sectionEval_comp`: let `a` be an endomorphism of `Spec Ω` with `a ≫ p₀ = p₀ ≫ γ` for a deck
  transformation `γ ∈ P`, and `w'` a point with `w' = a ≫ w`. Then `γ` maps `(w', p₀)` to
  `a ≫ (w, p₀)`, a point with the same underlying point as `(w, p₀)`, so by equivariance
  `z (w', p₀) = ρ(γ⁻¹) (z (w, p₀))`.

## Bijectivity

- `etaleTotal`: `P` as an étale `V`-scheme.
- `sigmaIso`: the isomorphism `∐_{g ∈ P} P ≅ P ×_V P` with the coproduct indexed by `P` itself
  (reindexed from `ULift P`); `ι_sigmaIso_hom_fst` and `ι_sigmaIso_hom_snd` give its
  components `g • ·` and `𝟙`.
- `sigmaIndex`: the index `g` of the component containing a point of `P ×_V P`; it is locally
  constant (`isLocallyConstant_sigmaIndex`), takes the value `g` on the `g`-th component
  (`sigmaIndex_apply`), and `sigmaIndex (h • y) = sigmaIndex y · h⁻¹`
  (`sigmaIndex_sectionAction`, from `ι_sigmaIso_hom_sectionAction`).
- `sigmaSection m`: the equivariant section over `P` equal to `ρ(g⁻¹) m` on the `g`-th
  component, hence to `m` on the diagonal (the component `g = 1`).
- `totalPoint`: `p₀` as a point of the étale neighbourhood `P` of `s`;
  `sectionPoint_totalPoint`: the point `(p₀, p₀)` lies in the component of `g = 1`.
- `fiberEval_surjective`: the germ of `sigmaSection m` at `(P, p₀)` evaluates to `m`.
- `nonempty_presheafFiber_linearEquiv`: the fibre of the presheaf at `p₀ ≫ π` is isomorphic to
  `N` as a `Λ`-module: sheafification induces an isomorphism on fibres, the fibre of the sheaf at
  `p₀ ≫ π` is the fibre at `p₀` of its pullback to `P` (weil-conjectures'
  `Etale.upperStarCompSheafFiberIso`), that pullback is the constant sheaf `N`
  (weil-conjectures' `GaloisCover.associatedModuleFunctorOver_comparisons`), and the fibre of a
  constant sheaf is its value (`sheafFiberConstantSheafIso`).
- `fiberEval_bijective`: for finite `N`, a surjection between finite sets of the same
  cardinality is bijective. `fiberEvalEquiv` is the resulting `Λ`-linear equivalence.

## Finite local constancy

**`isFiniteLocallyConstantSheaf_associatedModuleFunctorOver`.** If `N` is finitely generated
over `Λ`, the associated module sheaf is finite locally constant
(weil-conjectures' `Scheme.IsFiniteLocallyConstantSheaf`). Its pullback along `π` is isomorphic
to the constant sheaf `N` on `P` (`associatedModuleFunctorOver_comparisons`), which is finite
locally constant (`Etale.isFiniteLocallyConstantSheaf_constantSheaf`), and finite local
constancy descends along the surjective étale morphism `π`
(`IsFiniteLocallyConstantSheaf.of_upperStar_of_etale`).
