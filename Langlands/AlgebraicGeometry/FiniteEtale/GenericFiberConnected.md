# The generic fibre of a connected finite étale cover of a normal scheme

The module `Langlands.AlgebraicGeometry.FiniteEtale.GenericFiberConnected` proves that a
connected finite étale cover of an irreducible normal locally noetherian scheme stays connected
over the generic point, and that the Galois group of the residue field then acts transitively
on the geometric generic fibre. Together these are the geometric input of SGA 1, Exposé V,
Proposition 8.2 (printed p. 117): for `Y` connected, locally noetherian and normal with function
field `K`, the map `π₁(Spec K) → π₁(Y)` is surjective; by Proposition 6.9 (printed p. 113)
surjectivity amounts to the statement that the pullback of a connected étale cover to `Spec K`
is connected.

All declarations are in the namespace `AlgebraicGeometry.Scheme.FiniteEtale` and concern the
category `Y.FiniteEtale` of finite étale `Y`-schemes of weil-conjectures, with base change
functor `pullback η` along a morphism `η : T ⟶ Y`, geometric fibre functor `fiber s` at a
geometric point `s`, and connected objects in the sense of Mathlib's Galois categories
(`CategoryTheory.PreGaloisCategory.IsConnected`).

## Statements

- `isConnected_pullback_of_genericPoint_mem_range`: let `Y` be a scheme with
  `IsLocallyNoetherian Y` and `IrreducibleSpace Y` such that every local ring
  `Y.presheaf.stalk y` is a domain and integrally closed. Let `T` be a connected scheme,
  `η : T ⟶ Y` a preimmersion (`IsPreimmersion η`) whose image contains `genericPoint Y`, and `P`
  a connected finite étale `Y`-scheme. Then `(pullback η).obj P`, that is `P ×_Y T`, is a
  connected finite étale `T`-scheme. The main case is the generic point `Spec K(Y) → Y`.
- `exists_galoisOverHom_comp_eq`: let `Ω` be a separable closure of a field `K`
  (`IsSepClosure K Ω`, `IsSepClosed Ω`) and `Q` a connected finite étale `K`-scheme. For any two
  `K`-morphisms `y₁ y₂ : Spec Ω → Q` (points of the fibre of the small étale site of `Spec K` at
  `Spec Ω → Spec K`) there is `σ ∈ Gal(Ω/K)` with `galoisOverHom σ ≫ y₁ = y₂`, where
  `galoisOverHom σ` is `Spec σ` as a morphism over `Spec K`.
- `exists_galoisToAut_eq`: let `K`, `Ω` be as above, `η : Spec K ⟶ Y` any morphism and `P` a
  finite étale `Y`-scheme whose base change `(pullback η).obj P` is connected. Then for any two
  points `x`, `y` of the geometric fibre of `P` at `pointOfAlgebra Ω η = Spec Ω → Spec K → Y`
  there is `σ ∈ Gal(Ω/K)` whose action through weil-conjectures' `galoisToAut η`
  (precomposition with `Spec σ`) sends `x` to `y`.

## Proofs

- `isConnected_pullback_of_genericPoint_mem_range`. The total space of `P` is connected
  (`connectedSpace_of_isConnected`) and locally noetherian, being locally of finite type over
  `Y`. Its local rings are integrally closed domains, since `P → Y` is étale and those of `Y`
  are (weil-conjectures' `Scheme.isDomain_and_isIntegrallyClosed_stalk_of_etale_of_isDomain`),
  so it is irreducible (weil-conjectures' `irreducibleSpace_of_isDomain_stalk`: a connected
  locally noetherian scheme with integral local rings is irreducible). The structure morphism
  `P → Y` is finite and étale, hence closed and open, and `P` is nonempty, so its image is a
  nonempty clopen subset of the connected space `Y` and the morphism is surjective. The image
  of the generic point of `P` then has dense closure, so it is the generic point of `Y`.

  The projection `g : P ×_Y T → P` is a preimmersion, as a base change of `η`, hence a
  topological embedding. Its image is the preimage of the image of `η`
  (`Scheme.Pullback.range_fst`), so it contains the generic point of `P`. A subset of an
  irreducible space containing the generic point is irreducible: every nonempty open subset
  meets it in the generic point. So the image of `g` is irreducible, and `P ×_Y T`,
  homeomorphic to it, is irreducible and in particular connected; by weil-conjectures'
  `isConnected_of_connectedSpace`, it is a connected object of `T.FiniteEtale`.

- `exists_galoisOverHom_comp_eq`. The Library's `fieldFiberLift`
  (`Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut`) composes `K`-morphisms
  `Spec Ω → Q` with `Spec Ω̄ → Spec Ω`, where `Ω̄` is an algebraic closure of `Ω`; it is
  injective (`fieldFiberLift_injective`) and carries precomposition with `Spec σ` to the action
  of `fieldGaloisToAut K Ω σ` (`fieldGaloisToAut_fieldFiberLift`). By the Library instance
  `fieldGalois_isFundamentalGroup`, `Gal(Ω/K)` is a fundamental group of the fibre functor of
  `Spec K` at `Spec Ω̄`, so it acts transitively on the fibre of the connected object `Q`
  (Mathlib's `MulAction.IsPretransitive` instance for fundamental groups). Choose `σ` sending
  the lift of `y₁` to the lift of `y₂`; injectivity of `fieldFiberLift` gives
  `galoisOverHom σ ≫ y₁ = y₂`.

- `exists_galoisToAut_eq`. weil-conjectures' `pullbackFiberIso η (specAlgebraMap K Ω)`
  identifies the fibre of `P ×_Y Spec K` at `Spec Ω → Spec K` with the fibre of `P` at
  `Spec Ω → Spec K → Y`, by composing with the projection to `P`
  (`pullbackFiberIso_hom_app_left`). Write `x` and `y` as images of points `x'`, `y'` of the
  fibre of the connected `K`-scheme `P ×_Y Spec K`, and apply `exists_galoisOverHom_comp_eq` to
  get `σ` with `Spec σ ≫ x' = y'`. Since `galoisToAut η σ` also acts by precomposition with
  `Spec σ` (`galoisToAut_hom_app_left`), it sends `x` to `y`; points of a fibre are equal when
  their underlying morphisms of schemes are (`fiber_ext`).

## Declarations used

From the Library (module `Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut`, namespace
`Langlands.Henniart.Laumon`): `fieldFiberLift`, `fieldFiberLift_injective`,
`fieldGaloisToAut_fieldFiberLift`, `fieldGalois_isFundamentalGroup`.

From weil-conjectures: `AlgebraicGeometry.Scheme.FiniteEtale` with `pullback`, `fiber`,
`fiber_ext`, `pointOfAlgebra`, `galoisToAut`, `galoisToAut_hom_app_left`, `pullbackFiberIso`,
`pullbackFiberIso_hom_app_left`, `connectedSpace_of_isConnected`, `isConnected_of_connectedSpace`;
`AlgebraicGeometry.Scheme.pointSmallEtale`, `AlgebraicGeometry.Scheme.galoisOverHom`,
`AlgebraicGeometry.Scheme.specAlgebraMap`;
`AlgebraicGeometry.Scheme.isDomain_and_isIntegrallyClosed_stalk_of_etale_of_isDomain`;
`AlgebraicGeometry.irreducibleSpace_of_isDomain_stalk`.

From Mathlib: `AlgebraicGeometry.IsPreimmersion`, `AlgebraicGeometry.Scheme.Pullback.range_fst`,
`AlgebraicGeometry.IsLocallyNoetherian`, `genericPoint`, `IsIntegrallyClosed`, `IsSepClosure`,
`CategoryTheory.PreGaloisCategory.IsConnected`.

## Source

SGA 1 (Grothendieck, *Revêtements étales et groupe fondamental*, recomposed edition
arXiv:math/0206203v2), Exposé V, Proposition 6.9, printed p. 113, and Proposition 8.2, printed
p. 117.
