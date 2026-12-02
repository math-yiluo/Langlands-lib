# Strong multiplicity one for a division algebra from global Jacquet–Langlands (statement)

This module states one proposition,
`Langlands.Shimura.HarrisClozel.DivisionStrongMultiplicityOneReductionStatement`.
It is the implication used in Badulescu 2008, proof of Theorem 5.1(c) for
`n = 1`: strong multiplicity one for the discrete spectrum of `GL_{r+1}` and the
global Jacquet–Langlands transfer of Theorem 5.1(a) give strong multiplicity one
for the unit group of a central division algebra. The module contains no proof.

## Statement

```
DivisionStrongMultiplicityOneReductionStatement : Prop :=
  GeneralLinearDiscreteStrongMultiplicityOneStatement →
    DivisionGlobalJacquetLanglandsStatement →
      DivisionStrongMultiplicityOneStatement
```

- `GeneralLinearDiscreteStrongMultiplicityOneStatement` (module
  `Langlands.Shimura.Unitary.GeneralLinearDiscreteStrongMultiplicityOneStatement`):
  for every number field `F` and every `r`, two closed irreducible summands of
  the canonical `L²([GL_{r+1}])` whose finite constituents are isomorphic at all
  finite places outside a finite set are isometrically equivalent.
- `DivisionGlobalJacquetLanglandsStatement` (module
  `Langlands.Shimura.Unitary.DivisionGlobalJacquetLanglandsStatement`): for a
  central division algebra `A` of dimension `(r + 1)²` over a totally complex
  number field `F`, there is a map `𝒢` from the subrepresentations of the
  canonical `L²([A^×])` to those of the canonical `L²([GL_{r+1}])` that takes
  closed irreducible summands to closed irreducible summands, whose finite
  constituents correspond through every split chart at almost all finite places
  (`IsSplitConstituentTransfer`), and that reflects isometric equivalence of
  closed irreducible summands.
- `DivisionStrongMultiplicityOneStatement` (module
  `Langlands.Shimura.Unitary.DivisionStrongMultiplicityOneStatement`): for a
  central division algebra over a totally complex number field, two closed
  irreducible summands of the canonical `L²([A^×])` whose finite constituents
  are isomorphic at all finite places outside a finite set are isometrically
  equivalent.

All three propositions are stated for fields, algebras and local carriers in
`Type 0` and for `CentralSplitTorusCharacterStatement.{0}`.

## Why the implication holds

Let `F`, `A`, `T` and `T'` be as in `DivisionStrongMultiplicityOneStatement`,
with finite constituents that agree outside the finite set `bad`.

1. A nontrivial ring in which every nonzero element is a unit is a simple ring,
   so `A` is a central simple `F`-algebra, and its dimension is the square of
   its reduced degree, a positive integer. Write it `(r + 1)²`.
2. `DivisionGlobalJacquetLanglandsStatement` gives the map `𝒢`, and finite sets
   `bad_T`, `bad_{T'}` outside which `IsSplitConstituentTransfer` holds for `T`
   and for `T'`.
3. At a finite place `p` outside `bad ∪ bad_T ∪ bad_{T'}` choose finite
   constituents `τ ≅ τ'` of `T` and `T'` at `p`, and a split chart `s`. The
   transfer gives finite constituents `σ` of `𝒢 T` and `σ'` of `𝒢 T'` at `p`
   with `σ ∘ φ ≅ τ` and `σ' ∘ φ ≅ τ'`, where `φ = divisionSplitChart p s`.
   Then `σ ∘ φ ≅ σ' ∘ φ`, and since `φ` is a group isomorphism, `σ ≅ σ'`.
4. `GeneralLinearDiscreteStrongMultiplicityOneStatement` applied to `𝒢 T` and
   `𝒢 T'` (closed irreducible by the transfer) gives an isometric equivalence
   `𝒢 T ≃ 𝒢 T'`, and the injectivity clause of the transfer gives an isometric
   equivalence `T ≃ T'`.

This is Badulescu's argument: "We have seen that `σ'_v = 𝐆(σ')_v` for all
`v ∉ V`. The strong multiplicity one theorem for `G_d` implies then the strong
multiplicity one theorem for `G'_1`."

## Source

- A. I. Badulescu, *Global Jacquet–Langlands correspondence, multiplicity one
  and classification of automorphic representations*, Invent. Math. 172
  (2008), 383–438 (`badulescu-2008-global-jl`): Theorem 5.1, printed p. 413
  (LaTeX source `0704.2920.tex`, lines 1960–1980); proof of the theorem for
  `n = 1`, printed pp. 417–418, the deduction of (c) on p. 418.

This is derived content: the proposition records that the target follows from
the two premises, as in the source's proof.

## Boundary

This module states the implication and does not prove it. It does not prove
either premise.
