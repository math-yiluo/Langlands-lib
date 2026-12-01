# The finite coefficient model from lattice reductions

The module `Langlands.Correspondence.Laumon.LisseTorsionModelReduction`, namespace
`Langlands.Henniart.Laumon`, proves `LisseTorsionModelReductionStatement` (module
`Langlands.Correspondence.Laumon.LisseTorsionModelInputs`) by the theorem
`lisseTorsionModelReduction`. The statement says that four inputs about lattice reductions imply
`LisseTorsionModelStatement` (module `Langlands.Correspondence.Laumon.AdicEulerPoincareInputs`):

- `LisseLatticeReductionStatement`: every lisse `ℓ`-adic sheaf `F` on a nonempty open `U` of a
  smooth integral curve `X` over a finite field `k` has a finite locally constant lattice
  reduction `F₀` over a finite field `Λ` of characteristic `ℓ`; and for every such `Λ` the constant
  sheaf `Λ_U` is a finite locally constant lattice reduction of the constant lisse sheaf `ℚ̄_ℓ`;
- `LatticeReductionRankStatement`, `LatticeReductionSwanStatement` and
  `LatticeReductionEulerCharacteristicStatement`: a lattice reduction has the rank, the Swan
  conductors and the compact-support Euler characteristic of the sheaf.

The proof is bookkeeping: it applies the inputs with the right arguments. The page
`LisseTorsionModelInputs.md` explains the inputs and their sources; this page describes the
Lean proof.

## Auxiliary results

| Declaration | Statement |
| --- | --- |
| `natCast_functionField_ne_zero` | for `X : Over (Spec k)` with `X.left` integral and `ringChar k ≠ ℓ`, `ℓ` is nonzero in the function field of `X.left` |
| `compactEulerCharacteristic_congr` | isomorphic objects of `Dᵇc(X)⟦ℚ̄_ℓ⟧` have the same `compactEulerCharacteristic k ℓ X` |
| `compactEulerCharacteristic_lisseComplex_unit` | `lisseComplex ℓ U (LisseSheaf.unit ℓ)` and the monoidal unit `𝟙_` of `Dᵇc(U)⟦ℚ̄_ℓ⟧` have the same `compactEulerCharacteristic` over `openOver X U` |

**`natCast_functionField_ne_zero`.** First `(ℓ : k) ≠ 0`: otherwise `ringChar k` divides `ℓ`
(`ringChar.spec`), so it is `1` or `ℓ` (`Nat.dvd_prime`); the first is impossible in a field
(`CharP.ringChar_ne_one`), the second is excluded by hypothesis. The composite ring homomorphism
`k → Γ(Spec k) → Γ(X.left) → K(X.left)` of the inverse of `Scheme.ΓSpecIso`, the global sections
of the structure morphism `X.hom.appTop` and the germ at the generic point is injective, since
`k` is a field and `K(X.left)` is nonzero (`map_ne_zero`). It sends `(ℓ : k)` to `(ℓ : K(X.left))`
(`map_natCast`), which is therefore nonzero.

**Invariance under isomorphism.** The [Weil realization and Euler characteristic module](WeilRealizationEulerCharacteristic.md) provides `compactEulerCharacteristic_congr`. `compactEulerCharacteristic` is the alternating sum
of the dimensions of the compactly supported cohomology of the Weil realization
`weilRealization k ℓ X`. An isomorphism `e : K ≅ K'` gives an isomorphism of Weil realizations,
and weil-conjectures's `WeilComplex.compactlySupportedCohomologyEquivOfIso` gives linear
equivalences of the compactly supported cohomology in every degree; so the summands agree
(`LinearEquiv.finrank_eq`). The proof first installs `X.hom` as the `Over` instance on `X.left`
with its separatedness, finite type and quasi-compactness, as `compactEulerCharacteristic`
requires.

**`compactEulerCharacteristic_lisseComplex_unit`.** The two complexes are isomorphic. The
isomorphism is the image under `DerivedCategory.singleFunctor _ 0` of weil-conjectures's
`adicSheafEquivCondensedModTensorUnitIso`, which identifies the module object corresponding to
the unit adic sheaf with the unit module object over the condensed coefficient ring, followed by
`DerivedCategory.singleFunctorObjUnitIso`, which identifies the unit placed in degree `0` with
the unit of the derived category. It is an isomorphism in the ambient derived category; the
full faithfulness of the inclusion of `Dᵇc` (`ObjectProperty.fullyFaithfulι`, `preimageIso`)
makes it an isomorphism in `Dᵇc(U)⟦ℚ̄_ℓ⟧`. Then `compactEulerCharacteristic_congr` applies.

## The theorem `lisseTorsionModelReduction`

Introduce the four inputs `hEx`, `hRank`, `hSwan`, `hEC` and the data of
`LisseTorsionModelStatement`: `k`, `ℓ`, `X` with its instances, and `U`.

**First clause.** Let `F` be a lisse sheaf on `U`. The first clause of `hEx` gives a finite field
`Λ` with `ringChar Λ = ℓ` and a finite locally constant `F₀` with `IsLatticeReduction Λ U ℓ F F₀`.
This `F₀` is the model:

- its rank is `lisseRank ℓ U F` by `hRank` applied to `X.left`, `U`, `ℓ`, `Λ`, `F`, `F₀`;
- its compact-support Euler characteristic is that of `F` by `hEC`;
- for a point `z` and a `PointCompletionChoice` `c` at `z`, its Swan conductor
  `torsionCompletionSwan Λ F₀ c.datum` equals `completionSwan U ℓ F c.datum` by `hSwan` applied
  to the open `c.W`, the ideal `c.Q`, the datum `c.datum` and the proof
  `natCast_functionField_ne_zero ℓ X` that `ℓ` is nonzero in the function field.

**Second clause.** Let `Λ` be a finite field with `ringChar Λ = ℓ`. The second clause of `hEx`
says that `constantTorsionSheaf Λ U` is finite locally constant and a lattice reduction of
`LisseSheaf.unit ℓ`. So `hEC` rewrites `torsionCompactEulerCharacteristic` of `Λ_U` as
`compactEulerCharacteristic` of `lisseComplex ℓ U (LisseSheaf.unit ℓ)`, and
`compactEulerCharacteristic_lisseComplex_unit` identifies it with that of the unit, which is the
right-hand side of the second clause.

## Declarations used

From the Library: `LisseTorsionModelReductionStatement` and the four input statements
(`Langlands.Correspondence.Laumon.LisseTorsionModelInputs`); `LisseTorsionModelStatement`
(`Langlands.Correspondence.Laumon.AdicEulerPoincareInputs`); `compactEulerCharacteristic`,
`lisseComplex`, `openOver`, `PointCompletionChoice` and `torsionCompactEulerCharacteristic`
(`Langlands.Correspondence.Laumon.EulerPoincare`); `weilRealization`
(`Langlands.Correspondence.Laumon.FourierRealization`).

From weil-conjectures: `WeilComplex.compactlySupportedCohomologyEquivOfIso` (module
`WeilConjectures.WeilSheaf.CohomologyShift`, which this module imports),
`AlgebraicGeometry.ProEtale.adicSheafEquivCondensedModTensorUnitIso`,
`DerivedCategory.singleFunctorObjUnitIso` and `AlgebraicGeometry.ProEtale.LisseSheaf.unit`.

From Mathlib: `ringChar.spec`, `Nat.dvd_prime`, `CharP.ringChar_ne_one`, `map_natCast`,
`map_ne_zero`, `Scheme.ΓSpecIso`, `LinearEquiv.finrank_eq`, `DerivedCategory.singleFunctor` and
`ObjectProperty.fullyFaithfulι`.

The module sets the same local instance options as `LisseTorsionModelInputs`.

## Scope

The theorem proves the implication `LisseTorsionModelReductionStatement` only. It does not prove
any of the four inputs, so it does not prove `LisseTorsionModelStatement` itself.
