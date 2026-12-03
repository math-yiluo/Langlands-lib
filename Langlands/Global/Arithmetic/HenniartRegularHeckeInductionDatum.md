# Regular Hecke induction realizing a local Weil class, with its spaced Harris datum

The module `Langlands.Global.Arithmetic.HenniartRegularHeckeInductionDatum`
proves two theorems, `Langlands.Global.exists_regularHeckeInduction_datum` and
`Langlands.Global.exists_regularHeckeInduction_datum_at`. They are the
theorems `exists_regularHeckeInduction_realizeExactTC` and
`exists_regularHeckeInduction_realizeExactTC_at` of the module
`Langlands.Global.Arithmetic.HenniartRegularHeckeInductionExact`, with three
changes of hypotheses and a longer conclusion.

## Hypotheses

The hypotheses are those of the two theorems of
`HenniartRegularHeckeInductionExact`, except:

- the character realization is
  `HarrisDatumCharacterRealizationExactStabilizerSpacedStatement` (module
  `Langlands.Global.Arithmetic.HenniartHarrisDatumExactStabilizerSpacedStatement`)
  instead of `HarrisDatumCharacterRealizationExactStabilizerStatement`;
- Proposition 4.8 is
  `Harris.Proposition48ExactStabilizerSpacedStatement` (module
  `Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement`)
  instead of `Harris.Proposition48ExactStabilizerStatement`;
- the CM base field has even real degree, `hEven : Harris.HasEvenRealDegree F₀`
  (resp. `Harris.HasEvenRealDegree F` in the `_at` form).

## Conclusion

The conclusion of the theorems of `HenniartRegularHeckeInductionExact` is
kept: a relatively regular, conjugate-inverse Hecke character `ξ` of the CM
field `E'` (resp. `D`), a weak cuspidal automorphic induction `π` of `ξ` to the
CM base field, a geometric reciprocity candidate `eu` at the inducing place,
and a modulus-one scalar `z` such that the exact Weil induction class of the
reciprocity character of the local component of `ξ`, twisted by the unramified
character of `z`, is the prescribed induced class `Ind (characterClass η)`. The
`_at` form adds the unique place `u` of `D` above the distinguished place `v`,
that it lies over `v`, and that the places of `D` above `v` form a
subsingleton.

The conclusion also returns the data that produced the Hecke character:

- a reciprocity family `e` of the p-adic field `K` with
  `NormalizedReciprocity K e`;
- two field characters `χ χs : FieldCharacter K F'` (in the `_at` form,
  `FieldCharacter K B`);
- the spaced exact-stabilizer datum
  `Harris.IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ` for the
  given intermediate field `K₀` and place data `P Ps`: the exact-stabilizer
  datum `Harris.IsProposition48ExactStabilizerDatum e χ χs K₀ P Ps ξ`, the even
  real degree of the base field, and weights of `ξ` at distance at least two
  above each archimedean place of the base field (`Harris.IsRelativelySpaced`).

These are the data of the hypotheses of Harris (1998), Proposition 4.8, in the
form of `Harris.Proposition48ExactStabilizerSpacedStatement`. The monomial
cyclic transfer
`Langlands.Global.HenniartMonomialCyclicTransferExactStabilizerStatement`
takes them as premises, so a caller who applies that transfer to `ξ` needs
them.

## Proof

The proof is that of the module
`Langlands.Global.Arithmetic.HenniartRegularHeckeInductionExact`, which follows
the paired-place construction of Henniart (2000), §§3.3–3.7. It conjugates the
image of the completion Weil map to the prescribed Weil subgroup and transports
the character `η`. Geometric reciprocity gives a field character, which the
distinguished completion isomorphism carries to the prescribed local field.
`LocalClassField.CommonClosureReciprocityExistence` gives the reciprocity
family `e`. The spaced character realization gives `χ`, `χs` and a Hecke
character `ξ` with the exact-stabilizer datum and weights at distance at least
two, whose finite component agrees with that field character on units. With
`hEven` these form the spaced datum, and the spaced Proposition 4.8 (the
hypothesis `hHarris`) supplies the weak cuspidal induction `π`. The unit
agreement gives an unramified correction, whose inverse commutes with induction
and cancels the correction on the exact class of the character. The data `e`,
`χ`, `χs`, `NormalizedReciprocity K e` and the spaced datum are returned.

`exists_regularHeckeInduction_datum_at` uses the common-base completion
identification. Continuity extends agreement on the global field to the
completion, and the paired-place configuration gives the unique inducing place
above the distinguished place.

The construction also accepts a property `extra e χs` of the auxiliary
character as part of the realization. It carries that property through
induction and the distinguished-place transport. The two displayed theorems
use the always true property.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998), 177–210 (`harris-1998-local-langlands`):
  Proposition 4.8 and its proof, printed pp. 201–203.
- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur
  un corps p-adique*, Invent. Math. 139 (2000), 439–455
  (`henniart-2000-simple-proof`): §§3.3–3.7, printed pp. 449–451.
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor.
  Nombres Bordeaux 13 (2001) (`henniart-2001-langlands-locale-gln-jtnb`): §5.1,
  printed p. 177, and §5.5, printed pp. 178–179.
