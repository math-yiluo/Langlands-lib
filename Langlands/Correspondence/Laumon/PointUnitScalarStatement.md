# Endomorphisms of the unit act on all stalk cohomology by their degree-zero scalar

The module `Langlands.Correspondence.Laumon.PointUnitScalarStatement` states one proposition,
`PointUnitScalarStatement`, and does not prove it.

## Notation

`Λ` is a commutative condensed ring (`MonObj` and `IsCommMonObj` in sheaves of abelian groups on
`Profinite` for the coherent topology), `F` a commutative ring and `D(Spec F)` the derived category
of `Λ`-module objects on the pro-étale site of `Spec F`, a monoidal category with unit `𝟙` and
right unitor `ρ`. For a map `h : C₁ ⟶ C₂` in `D(Spec F)`, `pointComplexMap Λ h`
(`Langlands.Correspondence.Laumon.FourierFiniteCycles`) is the induced map of stalk coefficient
complexes `RΓ(Spec ℤ, Rπ_* C₁) ⟶ RΓ(Spec ℤ, Rπ_* C₂)`, `π : Spec F ⟶ Spec ℤ`, in the derived
category of modules over `Γ Λ`, the ring of global sections of `Λ`.

## Statement

`PointUnitScalarStatement`: for every `Λ`, every commutative ring `F`, every endomorphism
`s : 𝟙 ⟶ 𝟙` in `D(Spec F)` and every `c ∈ Γ Λ`, if the map induced in degree `0` by
`pointComplexMap Λ s` is the multiplication by `c`, then for every complex `C` on `Spec F` and
every `n : ℤ` the map induced in degree `n` by `pointComplexMap Λ e`, for the endomorphism
```
e : C ≅ C ⊗ 𝟙 ⟶ C ⊗ 𝟙 ≅ C      (ρ_C⁻¹, then C ◁ s, then ρ_C),
```
is the multiplication by `c`.

## Remarks

- The endomorphisms of the unit act on every object through the right unitor, naturally in the
  object; the endomorphism `e` is this action of `s` on `C`. The statement is the derived form of
  the fact that the action of `End(𝟙)` on cohomology is determined by its action on the
  cohomology of `𝟙`.
- Why it holds: in degree `n`, the cohomology of the stalk complex of `C` is identified with
  morphisms from the shifted pulled-back unit `Lπ^*(Λ[-n])` to `C` (`pointSectionsHomEquiv` in
  `Langlands.Correspondence.Laumon.PointStalkHom`); the map induced by `e` becomes composition
  with `e` (`pointSectionsHomEquiv_map` and naturality of the adjunction `Lπ^* ⊣ Rπ_*`), and the
  scalar `c` becomes precomposition with `Lπ^*` of the multiplication by `c` on `Λ[-n]`
  (`pointSectionsHomEquiv_smul`). By naturality of the right unitor, composition with `e` is
  precomposition with the action of `s` on `Lπ^*(Λ[-n])`, the shift of its action on
  `Lπ^*(Λ[0]) ≅ 𝟙`, which the hypothesis in degree `0` computes.
- The statement is used for the stalk of the arithmetic action on the unramified line at the lift
  of a rational point (`UnramifiedStrictLineReductionStatement` in
  `Langlands.Correspondence.Laumon.UnramifiedStrictLineReductionStatement`), with `F` the residue
  field of the strict target trait; it is stated for every commutative ring `F`.

## Source

Internal to the Library: a general fact about the monoidal derived category of module objects
on a point, used for the scalar `χ(σ')` of Laumon (1987), (2.5.2), printed p. 165, and Henniart
(1988), §4.3.
