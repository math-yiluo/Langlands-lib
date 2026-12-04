# Rational representatives of fixed classes of the minimal congruent Lie filtration

The fixed-representative theorem supplies the Lie algebra half of the
descent step at the end of the proof of KP
Theorem 13.5.1 (Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, 2023,
printed p. 476), for tori: every `Aut(K/F)`-fixed class of
`𝔱(K)_r / 𝔱(K)_s` has a rational representative. KP, who write `k` for the
base field, describe this identification in terms of the vanishing of
`H¹(Gal(K/k), 𝔤(K)_{x,s})`.
The proof uses the coset descent lemma
`MaximalUnramified.exists_add_fixed_of_unitSquare_scaling` (module
`Langlands.Geometry.Building.UnramifiedAdditiveCosetDescent`) and square
scaling in the Lie lattice.

## Setting

`F` is a nonarchimedean local field, `K = F^ur` (`inertiaFixedField F`) with
valuation ring `O` (`fixedFieldIntegers F`), `S` a torus over `F` and
`T = S_K = torusUnramifiedBaseChange F S`. The Lie algebra of `T` is the generic
Lie algebra `GenericLie O T` (a `K`-vector space). `𝔱(K)_s` is the minimal
congruent Lie filtration `minimalCongruentLie F T hT s`, an `O`-submodule.
`σ ∈ Aut(K/F)` acts on `Lie(T)` through the coefficients, by
`torusGenericLieConjugate F S σ` (module
`Langlands.Geometry.Building.TorusFiltration.MoyPrasadIntegerGalois`).

## Coordinates

- `torusGenericLieKernel F S : GenericLie O T ≃+ Additive (lieKernel S K)` compares
  `Lie(S_K)` with the Lie kernel of `S` with coefficients in `K`. It composes
  the canonical identification `GenericLie.equiv` with the pullback
  comparison `Lie.kernelBaseChangeLinearEquiv`. `torusGenericLieKernel_smul` says
  it is `K`-linear. `torusGenericLieKernel_conjugate` says it turns
  `torusGenericLieConjugate σ` into coefficient change `lieKernelMapLinear S σ`.
- From these, `torusGenericLieConjugate_one` and `torusGenericLieConjugate_mul`
  say that the coefficient maps form an action.
- `baseChangeMap_eq_torusGenericLieKernel_symm` (by `rfl`) writes base change
  `GenericLie.baseChangeMap : Lie(S) → Lie(S_K)` as coefficient extension
  `lieKernelMapLinear S (Algebra.ofId F K)` on Lie kernels, read back through
  `torusGenericLieKernel`. `torusGenericLieKernel_baseChangeMap` is the same
  identity read forward.
- `torusGenericLieConjugate_baseChangeMap` proves that base changes of vectors
  of `Lie(S)` are fixed by every `torusGenericLieConjugate σ`. In Lie-kernel coordinates
  this says that `σ` fixes coefficient extensions from `F`
  (`Lie.lieKernelMapLinear_base_fixed`).
- `torusGenericLieCoordinates F S : GenericLie O T ≃+ (Fin n → K)`, with
  `n = dim_F Lie(S)`, composes `torusGenericLieKernel` with the natural finite
  coordinates `Lie.finiteCoordinates S` at `K`. It is `K`-linear
  (`torusGenericLieCoordinates_smul`). By `torusGenericLieCoordinates_conjugate`
  it is semilinear: the coordinates of `σ X` are `σ` applied to the coordinates
  of `X`, by naturality of the finite coordinates.

## Results

- `exists_mem_minimalCongruentLie_coordinates_eq_unitSquare_smul` shows that if `c ∈ K×`
  has valuation one and `x ∈ 𝔱(K)_s`, then `c² • x ∈ 𝔱(K)_s`, and its coordinates
  are `c²` times those of `x`. Indeed `c²` lies in `O` and `𝔱(K)_s` is an
  `O`-submodule.
- `exists_baseChangeMap_eq_of_conjugate_fixed` shows that a vector `W ∈ Lie(S_K)` fixed by
  every `torusGenericLieConjugate σ` is the base change of a vector of `Lie(S)`.
  Its image under `torusGenericLieKernel` is fixed by every coefficient change.
  By `Lie.exists_lieKernelMapLinear_eq_of_fixed` it is then the coefficient
  extension of a vector of the Lie kernel of `S` over `F`.
- **`exists_mem_minimalCongruentLie_add_eq_baseChangeMap`.** Let `s ≥ 0` and
  `X ∈ Lie(S_K)` with `σ X - X ∈ 𝔱(K)_s` for every `σ ∈ Aut(K/F)`. Then there
  are `Y ∈ 𝔱(K)_s` and `Z ∈ Lie(S)` with `baseChangeMap Z = X + Y`.

## Proof of the main theorem

Apply `MaximalUnramified.exists_add_fixed_of_unitSquare_scaling` to
`V = Lie(S_K)`, the action `torusGenericLieConjugate`, the subgroup
`B = 𝔱(K)_s` and the coordinates `torusGenericLieCoordinates`.

- `B` is stable under `Aut(K/F)` by `minimalCongruentLie_mem_galois`, applied to
  the descent theorem `minimalCongruentUnramifiedDescentStatement`.
- The coordinates are injective and semilinear.
- `exists_mem_minimalCongruentLie_coordinates_eq_unitSquare_smul` supplies
  square scaling.

The lemma gives `Y ∈ 𝔱(K)_s` with `X + Y` fixed by every `σ`. The second result
then makes `X + Y` a base change.

The result applies to any `X ∈ Lie(S_K)` with Galois-fixed class modulo
`𝔱(K)_s`. Taking `X ∈ 𝔱(K)_r` for `r ≤ s` keeps the representative in
`𝔱(K)_r`, by antitonicity of the filtration.
