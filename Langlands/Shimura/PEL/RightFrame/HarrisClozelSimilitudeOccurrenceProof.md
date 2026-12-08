# Rational cohomological similitude occurrence

The theorem `clozelSimilitudeOccurrence D C` proves
`ClozelSimilitudeOccurrenceStatement D C`, which is stated in the module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeOccurrenceStatement`
(see its [paired page](HarrisClozelSimilitudeOccurrenceStatement.md) for the
full setup). This is the rational cohomological similitude occurrence
attached to a unitary summand. It follows Clozel 1991, Lemma 5.6 (printed
pp. 137–138), the nonvanishing (5.18) (p. 139) and its CM modification in
§5.3 (p. 143). The rationality of the finite part comes from Clozel 1990,
Proposition 3.16 (printed pp. 121–123), which Clozel 1991 cites on p. 134.

## Hypotheses and conclusion

The proposition is an implication with these hypotheses:

- `D` is a division datum (`D.IsDivision`) with Harris signature charts
  `C`. Either `3 ≤ r + 1`, so that the rank is at least three, or the
  totally real field `E` has a real place other than `C.distinguished`.
- `T₀` is a closed irreducible subrepresentation of the unitary `L²` space
  of `G₀(ℚ)\G₀(𝔸)`.
- `wt` is a regular weight, strictly decreasing at each embedding index.
  For every Clozel coefficient system `(ξK, ξ)` of weight `wt`
  (`C.IsClozelCoefficient wt ξK ξ`), `T₀` contains at the archimedean place
  an irreducible `(𝔤, K₀,∞)`-module `(ρ, π)` with
  `H^i(𝔤, K₀,∞; π ⊗ ξ) ≠ 0` for some `i`.

The conclusion gives a number field `K` with `j : K → ℂ`, an admissible
representation `π_f` of the finite adelic points of the similitude group
over `K`, and an algebraic representation `ρ` over `K`. Here
`ℂ ⊗_{K,j} π_f` is irreducible, and `ρ` is absolutely irreducible and of
regular highest weight. `π_f` occurs in the automorphic cohomology with
coefficient `ρ` in degree `r`. The CM scalars of `L` act at every finite
place through an algebraic Hecke character of `L`. For every prime `p` and
every factorization `π_f ≅ π_p ⊗ π^p`, there is a nonzero
`G₀(ℚ_p)`-equivariant map from `ℂ ⊗_{K,j} π_p` to `T₀` at `p`.

## Proof

The proof applies
`clozelSimilitudeOccurrence_of_coefficient_uniqueness_rationality` from
`Langlands.Shimura.PEL.RightFrame.ClozelRationalTensorOccurrence` to three
Library theorems:

- `clozelRationalCoefficient D C`, the rational coefficient;
- `D.closedIrreducibleArchimedeanConstituentUniqueness C`, uniqueness of
  the archimedean constituent of a closed irreducible summand;
- `D.similitudeCohomologicalRationality C`, rationality of cohomological
  finite parts of the similitude group.

The reduction runs as follows.

1. **Similitude summand.** `D.exists_clozelSimilitudeTensorRealization`
   uses the division datum and the rank-or-place hypothesis to choose a
   similitude tensor realization. Its finite factor intertwines nontrivially
   with `T₀`. This is the summand of Clozel 1991, Lemma 5.6.
2. **Archimedean constituent.** The uniqueness theorem identifies the
   restriction of the selected archimedean factor with the cohomological
   constituent of `T₀`. So, for each Clozel coefficient of weight `wt`, the
   hypothesis on `T₀` gives a nonzero cohomology class of that factor.
3. **Twists and degree.** `exists_clozelRationalTensorModel` in
   `Langlands.Shimura.PEL.RightFrame.ClozelRationalTensorModel` twists the
   factor by the norm multiplier character and the coefficient by the
   matching multiplier exponent (`clozelNormalizedCoefficient`). The real
   scalar actions cancel on the cohomology coefficients, as in (5.18) and
   the inverse real scalar action of Clozel 1991, §5.3. So the twisted
   coefficient still has nonzero cohomology. The twisted archimedean factor
   is essentially unitarizable, and the twisted coefficient is irreducible
   of regular weight. Degree concentration
   (`cmHarrisActualDegreeConcentration`), which takes the rank-or-place
   hypothesis, puts the nonzero class in degree `r`.
4. **Rational model.** Rationality gives a model of the twisted finite factor
   over a number field. `clozelRationalCoefficient D C` gives a compatible
   coefficient over that field with the same nonzero cohomology in degree
   `r`. This is the argument of Clozel 1990, Proposition 3.16.
5. **Admissibility and irreducibility.**
   `admissible_and_irreducible_of_complexModel` uses the complex comparison
   of the finite model. From admissibility and irreducibility of the twisted
   finite factor it gets admissibility of the model over the number field
   and irreducibility of its complexification.
6. **Algebraic scalar character.** The CM scalar character
   `Q.cmCentralCharacter L` of the twisted factor `Q` is a Hecke character
   of `L`. Its restriction to nonzero real scalars is the integral power
   `t ↦ t^e`, where `e` is the multiplier exponent
   (`cmCentralCharacter_atInfinity_realScalar`). The field `L` is imaginary
   quadratic, so its archimedean component is a continuous character of
   the full group `ℂ^×`. By `exists_complexCharacter_of_realScalarWeight`
   it has the form `z ↦ z^a · z̄^b` with integers `a` and `b`. Then
   `isAlgebraic_of_quadratic_realScalarWeight` gives
   `Q.isAlgebraic_cmCentralCharacter L`. The equivariant finite comparison
   transports the local scalar action at each finite place of `L` to the
   complexified finite model (`ClozelRationalTensorModel.cmCentralCharacter_action`).
7. **Local occurrence.** The finite comparison preserves the nonzero
   intertwiner with `T₀`. `nonzero_unitaryLocalIntertwiningMap_of_finite`
   restricts it along each prescribed factorization at a prime `p` and gives
   the required nonzero local map.
