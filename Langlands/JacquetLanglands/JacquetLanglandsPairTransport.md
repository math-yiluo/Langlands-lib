# Two facts on local Jacquet–Langlands pairs

The module `Langlands.JacquetLanglands.JacquetLanglandsPairTransport` proves two facts about the
relation `IsJacquetLanglandsPair F D n π τ` between a representation `π` of `GL_n(F)` and a
representation `τ` of the units of a central division algebra `D`.

## Declarations

- `unitsContinuousMulEquivOfAlgEquiv φ`: for an `F`-algebra isomorphism `φ : D ≃ₐ[F] D'` of
  finite-dimensional algebras with their module topologies, the induced topological group
  isomorphism `Dˣ ≃ₜ* D'ˣ` (`unitsContinuousMulEquivOfAlgEquiv_apply` evaluates it).
- `IsJacquetLanglandsPair.comp_algEquiv`: a pair `(π, σ)` for `D'` gives the pair `(π, σ ∘ φ)`
  for `D`. The dimension is transported by `φ`; irreducibility, admissibility and character
  values are transported along the topological group isomorphism
  (`isIrreducible_comp_continuousMulEquiv_iff`, `isAdmissible_comp_continuousMulEquiv`,
  `hasCharacterValue_comp_continuousMulEquiv_iff`); corresponding elements are carried to
  corresponding elements by `Corresponds.map_ringEquiv` with the identity of `F`.
- `IsJacquetLanglandsPair.isSquareIntegrable_of_norm_scalar`: if the scalar units `a ∈ Fˣ` act
  on the division member `τ` by complex numbers of absolute value one, then `π` is
  square-integrable. The central characters of `π` and `τ` agree on scalars
  (`IsJacquetLanglandsPair.scalarCharacter_eq`), the centre of `GL_n(F)` is the group of scalar
  matrices, so the central character of `π` is unitary, and an essentially square-integrable
  representation with unitary central character is square-integrable
  (`IsEssentiallySquareIntegrable.isSquareIntegrable_of_unitaryCentralCharacter`).
