# Inverting a homomorphism of split tori up to a multiple

The module `Langlands.Endoscopy.Weighted.CoverLeviTorusLattice` proves four
elementary facts on character and cocharacter lattices of split tori over a field
`k`, in the namespace `Langlands.GroupScheme`. They are used by
[CoverLeviTorusProof](CoverLeviTorusProof.md).

## Declarations

- `IsSplitTorus.eq_zero_of_nsmul_eq_zero (hT : IsSplitTorus T.toGrp) (hn : 0 < n)
  (h : n • ψ = 0) : ψ = 0` for `ψ : characterLattice T`: the character lattice
  of a split torus is torsion free. If `ψ ≠ 0`, the Library's
  `IsSplitTorus.exists_latticePairing_pos` gives a cocharacter `ν` with
  `⟨ψ, ν⟩ > 0`. Then `⟨n • ψ, ν⟩ = n ⟨ψ, ν⟩ > 0`, which contradicts `n • ψ = 0`.
- `IsSplitTorus.cocharacter_eq_zero_of_nsmul_eq_zero`: the same for
  `ν : cocharacterLattice T`. For every character `α`,
  `n ⟨α, ν⟩ = ⟨α, n • ν⟩ = 0`, so `⟨α, ν⟩ = 0`. The Library's
  `IsSplitTorus.cocharacter_eq_zero` then gives `ν = 0`.
- `IsSplitTorus.exists_comp_eq_nsmul_of_characters`: let `T`, `T'` be split tori
  and `g : T ⟶ T'` a homomorphism of commutative group schemes such that
  1. pulling back characters along `g` is injective
     (`g ≫ χ = g ≫ χ' → χ = χ'`), and
  2. every character `ψ` of `T` has a positive multiple `n • ψ` of the form
     `g ≫ χ`.

  Then there are `e > 0` and `g' : T' ⟶ T` with `g' ≫ g = e • 𝟙 T'`.
- `exists_nsmul_mem_of_finiteIndex`: every element `x` of an additive group has a
  positive multiple in a given subgroup `H` of finite index. The multiple is
  `H.index • x`.

## Proof of `exists_comp_eq_nsmul_of_characters`

The character lattice `X^*(T)` is a finitely generated `ℤ`-module
(`IsSplitTorus.finite_characterLattice`). Fix a finite generating set `s`, and
for each `ψ` choose `n ψ > 0` and `χ ψ` with `g ≫ χ ψ = n ψ • ψ`. Put
`e = ∏_{ψ ∈ s} n ψ`. Induction on the span of `s` shows that every
`ψ ∈ X^*(T)` has some `F ψ ∈ X^*(T')` with `g ≫ F ψ = e • ψ`. On a generator,
`n ψ` divides `e`, so `F ψ` is a multiple of `χ ψ`. Sums and integer multiples
are handled by additivity of composition. By injectivity (hypothesis 1), the
chosen `F` is additive and determined, so it is an additive map
`X^*(T) →+ X^*(T')`.

The Library's `IsSplitTorus.homOfCharacterMap` turns `F` into a homomorphism
`g' : T' ⟶ T` with `g' ≫ ψ = F ψ` for every character `ψ` of `T`
(`IsSplitTorus.homOfCharacterMap_comp`). A homomorphism into the split torus
`T'` is determined by its composites with the characters of `T'`
(`IsSplitTorus.hom_ext_of_characters`). For a character `χ'` of `T'`, both
`(g' ≫ g) ≫ χ' = F (g ≫ χ')` and `(e • 𝟙 T') ≫ χ' = e • χ'` pull back along `g`
to `e • (g ≫ χ')`. By injectivity they are equal, so `g' ≫ g = e • 𝟙 T'`.

## Provenance

These are standard facts on lattices of split tori, read through the
anti-equivalence between split tori and finitely generated free abelian groups
(for example Milne, *Algebraic Groups* (2017), Chapter 12). The third result is
the lattice form of the statement that an isogeny of split tori (injective on
characters, with image of finite index) has an inverse up to multiplication by a
positive integer `e`.
