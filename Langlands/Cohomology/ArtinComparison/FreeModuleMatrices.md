# Matrices of morphisms between finite free sheaves of modules

Module `Langlands.Cohomology.ArtinComparison.FreeModuleMatrices`, namespace
`Langlands.Cohomology.ArtinComparison`. It works over an arbitrary site `C` with a sheaf of rings
`S`, and treats morphisms between finite free sheaves of modules as matrices. The module is
internal to the Library: its contents are the standard calculus of matrices over the
endomorphism ring of the unit module. No literature source is followed.

## Matrices of endomorphisms of the unit

Entries are endomorphisms of the unit module `unit S`, that is, elements of Mathlib's ring
`End (unit S)`. Its multiplication follows function composition: `(f * g).asHom = g.asHom ≫ f.asHom`.

- `freeMat Φ : free K ⟶ free I`, for `Φ : Matrix I K (End (unit S))` with `I` finite, sends the
  `k`-th basis vector to `∑ i, Φ i k • eᵢ`. On summands this is `ιFree_freeMat`, and
  `free_hom_ext` says morphisms out of `free K` are determined on summands.
- `freeMat_comp`: `freeMat Φ ≫ freeMat Ψ = freeMat (Ψ * Φ)`. Also `freeMat_one`, `freeMat_add`,
  `freeMat_neg`, `freeMat_sub` and `freeMat_zero`.
- `πFree i : free I ⟶ unit S` is the projection to the `i`-th factor, obtained from the biproduct
  structure of a finite coproduct in a preadditive category (`ιFree_πFree`, `sum_πFree_ιFree`).
- `freeMatOf f` is the matrix of a morphism `f : free K ⟶ free I`, with entries
  `ιFree k ≫ f ≫ πFree i`. `freeMat_freeMatOf` and `freeMatOf_freeMat` show that `freeMat`
  and `freeMatOf` are mutually inverse.

## Transport along functors

For an additive functor `F` between categories of sheaves of modules and an isomorphism
`η : unit S' ≅ F.obj (unit S)`, `transportEnd F η` is the ring homomorphism
`e ↦ η.hom ≫ F.map e ≫ η.inv`. If `F` preserves the relevant coproducts, `mapFreeIso_freeMat`
shows that `F` carries the morphism with matrix `Φ` to the morphism with matrix
`Φ.map (transportEnd F η)`, up to Mathlib's isomorphisms `mapFreeIso`.

## Multiplication by sections

Let `T` be an initial object of `Cᵒᵖ`, that is, a terminal object of the site. Write `hT` for
the proof that it is initial.

- `scalarEnd hT a`, for a section `a` over `T`, is multiplication by the restrictions of `a`.
  On sections over `Y` it is `x ↦ x * a|_Y` (`scalarEnd_app`). It is built from Mathlib's
  bijection `unitHomEquiv` between morphisms out of the unit and global sections.
- `scalarEnd_mul`, `scalarEnd_one`, `scalarEnd_add` and `scalarEnd_zero` describe the ring
  structure. `scalarEnd_app_one` says that every endomorphism of the unit is multiplication by
  its value at `1` over `T`. `map_scalarEnd_map_app_one` is the matrix form of this.
- `scalarRingHom hT ψ` is the ring homomorphism `a ↦ scalarEnd hT (ψ a)`, for a ring
  homomorphism `ψ` from a commutative ring to the sections over `T`. It is surjective when `ψ` is
  (`scalarRingHom_surjective`).
- `unitHomAddEquiv hT N` identifies morphisms `unit S ⟶ N` additively with the sections of `N`
  over `T`, by evaluation at `1`. `unitHomAddEquiv_scalarEnd_comp` and `scalarEnd_comp_app_one`
  say that precomposition with `scalarEnd hT a` multiplies these values by `a`.

## A splitting criterion for cokernels

`isColimitCokernelCoforkOfSplitting` works in any preadditive category. Suppose
`f ≫ π = 0`, `σ ≫ π = 𝟙` and `π ≫ σ + τ ≫ f = 𝟙`. Then `π` is a cokernel of `f`, and the
morphism induced by `g` is `σ ≫ g`.
