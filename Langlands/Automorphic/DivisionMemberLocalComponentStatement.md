# The coefficients at a finite place of an irreducible summand of `L²([G'])`

Module `Langlands.Automorphic.DivisionMemberLocalComponentStatement`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. It states one proposition,
`DivisionMemberLocalComponentStatement`, and contains no proof.

In words: for the unit group `G' = Aˣ` of a central division algebra `A` over a number field `E`,
an irreducible closed invariant subspace `T` of `L²([G'])` and a finite place `w` of `E`, there
is one irreducible admissible representation `π` of `G'(E_w) = (E_w ⊗[E] A)ˣ` such that every
coefficient of `T` at `w` restricts on `(E_w ⊗[E] A)ˣ` to a linear combination of coefficients
of `π`. The representation `π` is the space of smooth vectors of the local component `T_w` of
`T`.

## Library notation

`G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`, `L²([G'])`, its right regular
representation `R' = RestrictionSplitCentre.canonicalL2RightAction E G' centralSplitTorusCharacter hG'`
and `Langlands.Analysis.IsIrreducibleSubrepresentation` are as on the page of
`DivisionOutsideComponentsPlaceLevelStatement`. `FiniteCompletion E w` is the completion `E_w`.
`memberCoefficients hG' w T` is defined in `Langlands.Automorphic.DivisionMemberGammaFactor`: the
functions `placeCoefficient hG' w y z` on `E_w ⊗[E] A`, equal to
`x ↦ ⟪y, R'(x) z⟫` on units (through `placeUnitChart w`) and to `0` on non-units, for `y`, `z ∈ T`
fixed by open subgroups of `G'(E_w)`.

`E_w ⊗[E] A` has its module topology over `E_w`, and `(E_w ⊗[E] A)ˣ` has Mathlib's topology of
units. `Langlands.IsAdmissible`, `Representation.IsIrreducible` and `biSmoothMatrixCoefficients`
are as on the page of `SimpleAlgebraGammaExistsStatement`.

## The statement

`DivisionMemberLocalComponentStatement` is the following proposition. Let `E` be a number field,
`r : ℕ`, and `A` a central `E`-algebra of dimension `(r + 1)²` in which every nonzero element is a
unit, with `hG'` the connected reductivity of its unit group scheme `G'`. Let `w` be a finite place
of `E` and `T` a subspace of `L²([G'])` with `IsIrreducibleSubrepresentation R' T`. Then there are
a complex vector space `V : Type` and `π : Representation ℂ (E_w ⊗[E] A)ˣ V` with
`Langlands.IsAdmissible π` and `π.IsIrreducible` such that for every
`f ∈ memberCoefficients hG' w T` the function `u ↦ f u` on `(E_w ⊗[E] A)ˣ` lies in
`biSmoothMatrixCoefficients π`.

## Why the statement is true

1. `[G']` is compact (`divisionAlgebraUnitsCompactQuotient`, module
   `Langlands.Global.DivisionAlgebraUnitsCompactQuotientProof`), and `T` is an irreducible unitary
   representation of `G'(𝔸_E) = G'(E_w) × G'(𝔸_E^w)`. The group `G'(E_w)` is of type I
   (Getz–Hahn, Theorem 3.10.2), so by the tensor product theorem for irreducible unitary
   representations of a product with a type I factor, `T ≅ T_w ⊗̂ T^w` with `T_w` an
   irreducible unitary representation of `G'(E_w)` and `T^w` one of `G'(𝔸_E^w)`. Here `G'(E_w)`
   acts on the first factor only.
2. `G'` is reductive and `E_w` is a nonarchimedean local field, so `T_w` is admissible
   (Getz–Hahn, Theorem 5.3.9 of Harish-Chandra and Bernstein), and the space `π = T_{w,sm}` of
   its smooth vectors is irreducible (Getz–Hahn, Proposition 5.3.8). `π` is an irreducible
   admissible representation of `G'(E_w)`.
3. A vector `z ∈ T` fixed by an open subgroup `K` of `G'(E_w)` lies in `T_w^K ⊗ T^w`, and
   `T_w^K` is finite-dimensional, so `z = Σ e_i ⊗ h_i` with `e_i ∈ T_w^K`. The same holds for
   `y = Σ e'_j ⊗ h'_j`. Then
   `⟪y, R'(x) z⟫ = Σ_{i,j} ⟪h'_j, h_i⟫ ⟪e'_j, T_w(x) e_i⟫`, and each `e ↦ ⟪e'_j, e⟫` is a linear
   form on `π` fixed by `K`, since `T_w` is unitary and `e'_j` is `K`-fixed. So
   `x ↦ ⟪y, R'(x) z⟫` is a linear combination of coefficients `x ↦ ℓ(π(x) e)` with `e` and `ℓ`
   smooth.
4. `placeUnitChart w` is a group isomorphism `G'(E_w) ≃* (E_w ⊗[E] A)ˣ`. It is also a
   homeomorphism: the topology of the `E_w`-points of the affine group scheme `G'` and Mathlib's
   topology of units are both the topology induced by `x ↦ (x, x⁻¹)` from the finite-dimensional
   `E_w`-vector space `(E_w ⊗[E] A) × (E_w ⊗[E] A)`. So `π`, transported to
   `(E_w ⊗[E] A)ˣ`, has the same smooth vectors and smooth linear forms, and the restriction of
   `placeCoefficient hG' w y z` to the units lies in `biSmoothMatrixCoefficients π`.

## Comparison with the source

Getz–Hahn state Proposition 5.3.8 and Theorem 5.3.9 for the `F`-points of a reductive group over
a nonarchimedean local field `F`, and Theorem 3.10.2 for affine algebraic groups over local fields
of characteristic `0`. The statement uses them for `G'(E_w)`, with `G'` the unit group of
`A`. It asks only for the inclusion of the coefficients of `T` at `w` in the span of the
coefficients of one irreducible admissible `π`, which is the input of Godement–Jacquet's
Theorem 3.3 in `SimpleAlgebraGammaExistsStatement`.

## Sources

* J. R. Getz, H. Hahn, *An Introduction to Automorphic Representations, with a view toward
  trace formulae*, Graduate Texts in Mathematics 300, Springer, 2024. Retained source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`. Theorem 3.10.2 (type I),
  printed p. 97. Proposition 5.3.8 (irreducibility of smooth vectors) and Theorem 5.3.9
  (admissibility of irreducible unitary representations), printed p. 141.
