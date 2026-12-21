# Splitting of a torus over the fixed field of its character action

Let `F` be a field with separable closure `Ω`, and let `T` be a torus over `F`.
The Galois group `Gal(Ω/F)` acts on the character lattice `X^*(T_Ω)`. Every
torus splits over some finite Galois extension, and a finite Galois extension
`E/F` splits `T` exactly when `Gal(Ω/E)` acts trivially on `X^*(T_Ω)`
(Borel, *Linear Algebraic Groups*, §8.12; Springer, *Linear Algebraic Groups*, 13.1.1).

## Lean

- `Langlands.GroupScheme.isSplitTorus_of_fixingSubgroup`: for a finite Galois
  intermediate field `E` of `Ω/F` such that every `g` in `E.fixingSubgroup`
  fixes every character of the base change of `T` to `Ω`
  (`characterLattice.galoisRepresentation F Ω T g χ = χ`), the base change of `T`
  to `E` is a split torus.

## Proof

1. `Geometry.Building.exists_finiteGaloisSplittingField_inside` gives a finite
   Galois splitting field `E₀ ⊆ Ω` of `T`. Put `L = E ⊔ E₀`. It is finite Galois over
   `F`, `T` splits over it (`WeilProductRestriction.isSplitTorus_of_le`), and `L/E`
   is finite Galois.
2. Apply `IsSplitTorus.of_galoisFixedCharacters` (in
   `GroupScheme/Rational/RootFixedTorusSplitting`) to `T_E` and the finite Galois
   extension `L/E`. It says that a torus over `E` splits when it splits over `L` and
   `Gal(L/E)` acts trivially on its characters over `L`. Splitting of `T_E` over `L`
   is splitting of `T` over `L`, transported along the isomorphism of iterated base
   changes (`groupTowerIsoOf`).
3. Triviality of the action. Let `σ ∈ Gal(L/E)` and let `χ'` be a character of
   `T_L`. Lift `σ`, viewed in `Gal(L/F)`, to some `g' ∈ Gal(Ω/F)`
   (`AlgEquiv.restrictNormalHom_surjective`). Then `g'` fixes `E`. Since `T_L` is
   split, extension of characters from `L` to `Ω` is injective
   (`IsSplitTorus.characterLattice_baseChange_bijective`). It turns the action of
   `g'|_L` into the action of `g'` on characters over `Ω`
   (`characterLattice.towerExtension_restrictNormal`), and the hypothesis makes that
   action trivial. So `σ` fixes `χ'` as an automorphism over `F`, and also over `E`
   by `characterLattice.galoisRepresentation_scalarExtension`.
