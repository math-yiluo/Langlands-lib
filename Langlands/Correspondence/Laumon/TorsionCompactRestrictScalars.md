# Compactly supported cohomology and restriction of scalars

The module `Langlands.Correspondence.Laumon.TorsionCompactRestrictScalars`, namespace
`Langlands.Henniart.Laumon`, compares the compactly supported cohomology of an étale sheaf of
`L`-vector spaces with that of the same sheaf viewed, by restriction of scalars, as a sheaf of
`Λ`-vector spaces, for a homomorphism of fields `Λ → L` with `Λ` finite. The consequence used
elsewhere is the formula

`χ_c^Λ(G) = [L : Λ] · χ_c^L(G)`

for the finite-coefficient Euler characteristic `torsionCompactEulerCharacteristic` of the module
`Langlands.Correspondence.Laumon.EulerPoincare`.

## Notation

- `Λ` and `L` are fields in the universe `u + 1` with `[Algebra Λ L]`, and `Λ` is finite.
  `[L : Λ]` is `Module.finrank Λ L` (which is `0` if `L` is infinite-dimensional over `Λ`).
- `k` is a field, `Y` a scheme and `f : Y ⟶ Spec k` a morphism with
  `[HasCompactification f]`.
- `G` is a sheaf of `L`-modules on the small étale site of `Y`, and
  `(Sheaf.restrictScalars Y.smallEtaleTopology (algebraMap Λ L)).obj G` is `G` with scalars
  restricted to `Λ` (weil-conjectures, `Algebra.Category.ModuleCat.Sheaf.RestrictScalars`).
- `torsionCompactCohomology Λ f G i` is `H^i_c(Y_k̄, G)`, computed after pullback to the geometric
  fibre `Y_k̄` (module `EulerPoincare`).

## Contents

- `torsionCompactCohomologyRestrictScalarsIso Λ L f G i`: an isomorphism of `Λ`-modules between
  `H^i_c` of `G` with scalars restricted to `Λ` and `H^i_c(Y_k̄, G)` with scalars restricted to
  `Λ`.
- `finrank_restrictScalars_obj Λ L V`: for an `L`-module `V`,
  `finrank_Λ V = [L : Λ] · finrank_L V` (no finiteness is assumed of `Λ` here).
- `finrank_torsionCompactCohomology_restrictScalars Λ L f G i`: the dimension over `Λ` of `H^i_c`
  of the restricted sheaf is `[L : Λ]` times the dimension over `L` of `H^i_c(Y_k̄, G)`.
- `torsionCompactEulerCharacteristic_restrictScalars Λ L f G`:
  `χ_c^Λ` of the restricted sheaf is `[L : Λ] · χ_c^L(G)`.

## Proofs

The isomorphism is a composite of coefficient-change comparisons from weil-conjectures. Pullback
along the projection of the geometric fibre commutes with restriction of scalars
(`Etale.upperStarRestrictScalarsIsoSheaf`); restriction of scalars is exact, so it commutes with
placing a sheaf in degree `0` of the derived category (`Functor.mapDerivedCategorySingleFunctor`);
derived compactly supported global sections commute with derived restriction of scalars
(`Etale.compactlySupportedGlobalSectionsRestrictScalarsIso`); and the cohomology of a complex
commutes with the exact functor of restriction of scalars
(`Functor.mapDerivedCategoryHomologyFunctorIso`).

The dimension formula for an `L`-module `V` is the tower law `Module.finrank_mul_finrank` for
`Λ ⊆ L` acting on `V`. The Euler characteristic formula follows by summing the dimension formula
over the degrees: `χ_c` is the sum `∑ᶠ i, (-1)^i dim H^i_c`, and in `ℤ`, which has no zero
divisors, multiplication by the constant `[L : Λ]` commutes with `∑ᶠ` without any finiteness
hypothesis on the support (`mul_finsum`).
