# A lattice reduction has the same compact-support Euler characteristic

The module `Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicProof`,
namespace `Langlands.Henniart.Laumon`, proves
`latticeReductionEulerCharacteristic : LatticeReductionEulerCharacteristicStatement`, the
statement of the module `Langlands.Correspondence.Laumon.LisseTorsionModelInputs`.
[Statement](LisseTorsionModelInputs.md)

Let `X` be a smooth integral curve over a finite field `k`, `ℓ ≠ char k` a prime, `U ⊆ X` a
nonempty open, `Λ` a finite field, `F` a lisse `ℓ`-adic sheaf on `U` and `F₀` a finite locally
constant étale sheaf of `Λ`-modules on `U` that is a lattice reduction of `F`
(`IsLatticeReduction Λ U ℓ F F₀`). Then
`torsionCompactEulerCharacteristic Λ (openOver X U).hom F₀ =
compactEulerCharacteristic k ℓ (openOver X U) (lisseComplex ℓ U F)`, that is,
`χ_c(U_k̄, F₀) = χ_c(U_k̄, F)`, the right side being the compact-support Euler characteristic
of `F` placed in degree `0`.

## The proof

The theorem is the term
`latticeReductionEulerCharacteristicReduction finiteLocallyConstantGenericIso
latticeReductionModelStatement`. It applies
`latticeReductionEulerCharacteristicReduction`, the proof of
`LatticeReductionEulerCharacteristicReductionStatement` (the implication
`FiniteLocallyConstantGenericIsoStatement → LatticeReductionModelStatement →
LatticeReductionEulerCharacteristicStatement`), to proofs of its two hypotheses:
[Reduction](LatticeReductionEulerCharacteristicReduction.md)
[Inputs](LatticeReductionEulerCharacteristicInputs.md)

* `finiteLocallyConstantGenericIso : FiniteLocallyConstantGenericIsoStatement` (module
  `Langlands.Correspondence.Laumon.FiniteLocallyConstantGenericIsoProof`): on a nonempty open,
  with integrally closed local rings, of an integral locally noetherian scheme, two finite
  locally constant étale sheaves of modules over a finite field whose generic Galois modules are
  isomorphic are isomorphic. [Uniqueness](FiniteLocallyConstantGenericIsoProof.md)
* `latticeReductionModelStatement : LatticeReductionModelStatement` (module
  `Langlands.Correspondence.Laumon.LatticeReductionModelProof`): if the generic monodromy of `F`
  acts in a basis by matrices `A g` over the ring of integers `𝒪_E` of a finite extension `E` of
  `ℚ_ℓ` in `ℚ̄_ℓ`, then for every ring homomorphism `φ : 𝒪_E → Λ` to a finite field there is a
  finite locally constant étale sheaf `G` of `Λ`-modules on `U` whose generic Galois module acts
  in a basis by `(A g).map φ`, with `χ_c(U_k̄, G) = χ_c(U_k̄, F)`.
  [Existence](LatticeReductionModelProof.md)

The reduction combines them as follows. Unpacking `IsLatticeReduction` gives the matrices
`A g` and the reduction `φ`. The model statement gives a sheaf `G` with the required Euler
characteristic whose generic Galois matrices are those of `F₀`, so the generic Galois modules of
`G` and `F₀` are isomorphic. Since the smooth curve `X` is integral, locally noetherian and has
integrally closed local rings, the uniqueness statement gives `G ≅ F₀`, and isomorphic sheaves
have the same `torsionCompactEulerCharacteristic`.

The module imports `Langlands.MathlibBase`,
`Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicReduction`,
`Langlands.Correspondence.Laumon.FiniteLocallyConstantGenericIsoProof` and
`Langlands.Correspondence.Laumon.LatticeReductionModelProof`.
