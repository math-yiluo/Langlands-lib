# The field of a level and splitting of tori there

A level `i : Level F K` of Kaletha's gerbe construction (`Langlands.Endoscopy.Rigid.Level`,
file `Rigid/Gerbe.lean`) carries an open normal subgroup `N = i.subgroup` of `Γ = Gal(K/F)`,
`K` a separable closure of `F`. This module attaches to it the finite Galois extension `E/F`
with `Gal(K/E) = N` and transports a splitting criterion for tori to `E`.

## Contents

- `Level.field i : IntermediateField F K`: the fixed field of `N`.
- `Level.fixingSubgroup_field`: `Gal(K/E) = N` (Galois correspondence for open subgroups,
  `GaloisCohomology.fixingSubgroup_fixedField_openSubgroup`).
- Instances `Level.finiteDimensional_field` and `Level.isGalois_field`: `E/F` is finite and
  Galois (`N` is open and normal).
- `Level.quotEquiv i : i.Quot ≃* Gal(E/F)`: the quotient `Γ_{E/F} = Γ/N` is identified with
  `Gal(E/F)` by restriction (`InfiniteGalois.normalAutEquivQuotient`); `Level.quotEquiv_mk`
  says that the class of `σ` goes to `σ|_E`, by definition.
- `GroupScheme.isSplitTorus_of_fixingSubgroup_cocharacters`: a torus `T` over `F` splits over a
  finite Galois intermediate field `E ⊆ K` as soon as `Gal(K/E)` acts trivially on
  `X_*(T_K)`.
- `Level.isSplitTorus_field`: hence a torus splits over the field of every level whose
  subgroup fixes `X_*(T_K)` pointwise.

## Proof of the splitting criterion

Choose a finite Galois splitting field `E₀ ⊆ K` of `T`
(`Geometry.Building.exists_finiteGaloisSplittingField_inside`) and put `L = E ⊔ E₀`; `T` splits
over `L` (`WeilProductRestriction.isSplitTorus_of_le`). It remains to descend the splitting from
`L` to `E`, for which `IsSplitTorus.of_galoisFixedCharacters` asks that `Gal(L/E)` fix every
character of `T_L`. An element `g ∈ Gal(L/E)` lifts to some `g' ∈ Gal(K/F)`, which fixes `E`;
by hypothesis `g'` fixes `X_*(T_K)`, hence `g` fixes `X_*(T_L)` (extension of cocharacters
`L → K` is a Galois-equivariant bijection, `cocharacterLattice.towerExtension_galois`), hence `g`
fixes `X^*(T_L)` because the character–cocharacter pairing of the split torus `T_L` is perfect
and Galois-equivariant (`latticePairing_galoisRepresentation`). Finally the action on characters
of `T_L` viewed over `E` is the action over `F` (`characterLattice.galoisRepresentation_scalarExtension`).
