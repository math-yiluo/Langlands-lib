# The finite-adelic action on relative cohomology of central character forms

The module `Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacterCohomology` works with the
data of `Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacter`: a central simple unitary
datum `D` with signature charts `C`, the archimedean stabilizer `K∞ = D.archimedeanCentralizer C`,
the complexified Lie algebra `𝔤_ℂ = D.complexLieAlgebra`, a group `Z` with a homomorphism
`z : Z →* K∞` whose image commutes with `K∞` (`hz`) and acts trivially by the adjoint action
(`had`), a character `χ : Z →* ℂˣ`, a field `K` with `ℂ` a `K`-algebra, and an algebraic
representation `ρ` of the similitude group over `K` on `W`.

Write `𝒜_χ = D.automorphicCharacterForms C z χ` for the automorphic forms on which `Z` acts
through `χ` by right translation, with its actions of `K∞`, of `𝔤_ℂ` and of the finite-adelic
points `GG(𝔸_f)` (`automorphicCharacterKAction`, `automorphicCharacterLieAction`,
`automorphicCharacterFiniteAction`), and `W_{χ⁻¹} = D.coefficientCharacterVectors C z χ⁻¹ ρ` for
the vectors of `ℂ ⊗_K W` on which `Z` acts through `χ⁻¹`, with its actions of `K∞` and `𝔤_ℂ`.
The action of `GG(𝔸_f)` on `𝒜_χ` commutes with the other two
(`automorphicCharacterFiniteAction_commute_k`, `automorphicCharacterFiniteAction_commute_lie`).

- `automorphicCharacterCohomologyAction D C z χ hz had ρ i` is the representation of `GG(𝔸_f)`
  on the relative Lie algebra cohomology `H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})` in which `h` acts
  through the coefficient map `φ ⊗ w ↦ (h · φ) ⊗ w`. It is
  `tensorCohomologyRepresentation` of
  `Langlands.Representation.Archimedean.RelativeCohomologyRepresentation` for these data.
- `isSemisimpleRepresentation_automorphicCharacterCohomologyAction` proves: if `W` is
  finite-dimensional over `K` and `GG(𝔸_f)` acts semisimply on `𝒜_χ`, then it acts semisimply
  on `H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`. The Lie algebra `𝔤_ℂ` is finite-dimensional
  (`CentralSimpleUnitaryData.finite_complexLieAlgebra`) and so is `W_{χ⁻¹}`, a subspace of
  `ℂ ⊗_K W`; the statement is then
  `isSemisimpleRepresentation_tensorCohomologyRepresentation`.

In Matsushima's formula as written by Harris and Taylor (*The Geometry and Cohomology of Some
Simple Shimura Varieties*, §III.2, printed p. 103), the finite-adelic group acts on the
relative cohomology of the automorphic forms through the forms, as here.
