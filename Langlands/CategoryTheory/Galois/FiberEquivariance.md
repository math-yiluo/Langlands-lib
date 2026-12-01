# Equivariance on fibres for a group with transitive connected fibres

The module `Langlands.CategoryTheory.Galois.FiberEquivariance` proves two facts about a Galois
category that turn transitivity of a group action on the fibres of connected objects into
equivariance.

Their context is SGA 1, Exposé V, Proposition 6.9 (printed p. 113). There an exact functor
between Galois categories, compatible with fibre functors, induces a continuous homomorphism `u`
between the fundamental groups, and the proposition states that three conditions are equivalent:
(i) `u` is surjective; (ii) the functor sends connected objects to connected objects; (iii) the
functor is fully faithful. SGA 1 states this equivalence without proof. The second statement below
proves directly, without topology, the equivariance implication relevant to the passage from (ii)
to (iii): if `ρ(H)` acts transitively on the fibre of every connected object (the analogue of
(ii)), then every map between two fibres that commutes with `ρ(H)` commutes with all of `G`.

## Setting

`C` is a Galois category (`CategoryTheory.GaloisCategory`) with a fibre functor
`F : C ⥤ FintypeCat` (`CategoryTheory.PreGaloisCategory.FiberFunctor`). `G` is a group acting on
every fibre `F.obj X`, naturally in `X` (`CategoryTheory.PreGaloisCategory.IsNaturalSMul F G`):
for a morphism `f : X ⟶ Y`, `F.map f (g • x) = g • F.map f x`. `ρ : H →* G` is a homomorphism of
groups. The transitivity hypothesis `hρ` says: for every connected object `X`
(`CategoryTheory.PreGaloisCategory.IsConnected X`) and all `x y : F.obj X` there is `h : H` with
`ρ h • x = y`.

No topology on `G` and no relation between `G` and the automorphism group of `F` is assumed; in
the application `G` is a fundamental group of a scheme and `H` a Galois group of a field.

## Statements

Both are in the namespace `CategoryTheory.PreGaloisCategory`.

- `exists_smul_eq_of_isPretransitive_connected`: under `hρ`, for every `g : G`, every object `X`
  and every `x : F.obj X` there is `h : H` with `ρ h • x = g • x`.
- `map_smul_of_map_smul_comp`: under `hρ`, let `X`, `Y` be objects and `φ : F.obj X → F.obj Y`
  a map of sets with `φ (ρ h • x) = ρ h • φ x` for all `h` and `x`. Then
  `φ (g • x) = g • φ x` for all `g : G` and `x : F.obj X`.

The map `φ` in the second statement is an arbitrary map of sets, not assumed to come from a
morphism of `C`.

## Proofs

- `exists_smul_eq_of_isPretransitive_connected`: by Mathlib's
  `CategoryTheory.PreGaloisCategory.fiber_in_connected_component`, `x` is the image under
  `F.map i` of a point `y` of the fibre of a connected object `Y`, for some `i : Y ⟶ X`. By `hρ`
  there is `h` with `ρ h • y = g • y`; applying `F.map i` and naturality of both actions gives
  `ρ h • x = g • x`.
- `map_smul_of_map_smul_comp`: the fibre functor preserves finite products, so the fibre of
  `X ⨯ Y` is the product of the fibres (weil-conjectures' `CategoryTheory.Functor.prodEquiv`,
  applied to `F` composed with the inclusion of finite types, with
  `Functor.map_fst_prodEquiv_symm` and `Functor.map_snd_prodEquiv_symm`). Let `z` be the point
  of `F.obj (X ⨯ Y)` with coordinates `(x, φ x)`. The first statement gives `h` with
  `ρ h • z = g • z`. Projecting along `prod.fst` and `prod.snd`, by naturality,
  `ρ h • x = g • x` and `ρ h • φ x = g • φ x`. Hence
  `φ (g • x) = φ (ρ h • x) = ρ h • φ x = g • φ x`.

The product construction above proves the equivariance implication underlying full faithfulness
in SGA 1, Exposé V, Proposition 6.9. SGA 1 does not give this argument; it states the proposition
without proof.

## Declarations used

From Mathlib: `CategoryTheory.GaloisCategory`, `CategoryTheory.PreGaloisCategory.FiberFunctor`,
`CategoryTheory.PreGaloisCategory.IsNaturalSMul`,
`CategoryTheory.PreGaloisCategory.IsConnected`,
`CategoryTheory.PreGaloisCategory.fiber_in_connected_component`, `FintypeCat.incl`.

From weil-conjectures (module
`WeilConjectures.EtaleCohomology.Purity.RealSheaves.LocalSystems`):
`CategoryTheory.Functor.prodEquiv`, `CategoryTheory.Functor.map_fst_prodEquiv_symm`,
`CategoryTheory.Functor.map_snd_prodEquiv_symm`.

## Source

SGA 1 (Grothendieck, *Revêtements étales et groupe fondamental*, recomposed edition
arXiv:math/0206203v2), Exposé V, Proposition 6.9, printed p. 113, for the context of the
equivalence between preservation of connected objects and full faithfulness; the proofs here are
not taken from it.
