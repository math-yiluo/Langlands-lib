# The member of a Hilbert sum carrying a summand of the supercuspidal division class

The module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalSummandClass` (namespace
`Langlands.Shimura.HarrisClozel`) concerns a closed irreducible subrepresentation `T` of the
canonical quotient `L²` of the unit group of `A`, in the class `IsSupercuspidalDivisionSummand`,
that projects injectively onto a member `P i₀` of a Hilbert sum family of irreducible summands
with factorization data `D`.

## Declarations

- `member_starProjection_injective`: `P i₀`, as a subrepresentation, projects injectively onto
  `P i₀`.
- `exists_common_isFiniteConstituent`: at every finite place `p`, the component of `D i₀` is a
  finite constituent of both `T` and `P i₀` (`isFiniteConstituent_of_starProjection_ne_zero`).
- `isSupercuspidalDivisionSummand_member`: `P i₀`, as a subrepresentation, is in the class: the
  constituent of `T` at the first division place is equivalent to the component of `D i₀`
  (`exists_equiv_of_isFiniteConstituent`), which embeds in `P i₀`.
- `exists_supercuspidalPartner_member`: for a local model `Δ₁` with chart `t₁`, the component of
  `D i₀` at the first division place, transported to `Δ₁ˣ`, is equivalent to a Jacquet–Langlands
  partner (`completionJacquetLanglandsPair`) of a supercuspidal representation that is
  square-integrable (`isJacquetLanglandsPair_of_isDivisionLocalTransfer`,
  `norm_eq_one_of_isFiniteConstituent`, `IsJacquetLanglandsPair.isSquareIntegrable_of_norm_scalar`).
