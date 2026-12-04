# The common-Levi length bound on the literal normalized Jacquet module

The unitary part of the ordinary normalized Jacquet module along a
semistandard parabolic with the inducing Levi has length at most the number
of classes in the common-Levi Weyl quotient. The inducing representation is
an irreducible discrete series on the literal Levi.

The represented length bound applies after pulling the split-centre quotient
Haar measure back to the represented Levi. Pushing this measure forward to
the quotient by the full centre preserves the square-integrability premise.
`representedLeviInductionEquivLiteral` identifies the two normalized
inductions by transport of their identical parabolic, Levi and radical
point subgroups. The two successive pullbacks of the inducing representation
are the pullback along their composite.
The unitary Jacquet module respects this equivalence. The length comparison
in `RationalSemistandardUnitaryJacquetComparison` reads the result on the
literal Jacquet action.

The length calculation is the common-Levi case of Waldspurger's proof
of Proposition V.1.1, using Lemmas III.3.2 and III.3.3.
[La formule de Plancherel pour les groupes p-adiques](https://doi.org/10.1017/S1474748003000082)

## Temperedness of the literal induction

`isNormalizedExponentTempered_normalizedInduction_literal` takes a connected reductive `G` over a nonarchimedean local field, a semistandard spectral index `p` with a cocharacter presentation, a split component of the chosen Levi model of `p` whose split centre `C` is normal, a Borel measurable structure and a Haar measure on the quotient of the Levi of `p` by `C`, and an irreducible admissible representation of the Levi of `p` that is square integrable modulo `C` for this measure. It states that the normalized induction of this representation from the parabolic of `p` satisfies the normalized-exponent temperedness condition. The proof uses the same represented parabolic and inducing-representation transport as the length bound. The full central quotient measure makes the transported inducing representation square integrable modulo the centre. `squareIntegrableNormalizedTempered` applies Renard VII.2.1, Remark 2, and `leviInductionNormalizedTempered` applies VII.2.2 to the represented induction. The equivalence with the literal induction transports the exponent condition back to the semistandard model.

See David Renard, *Représentations des groupes réductifs p-adiques*, French version of 9 July 2026, VII.2.1–VII.2.2, pp. 227–228. Registered source `renard-2026-representations-groupes-reductifs-padiques`, SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
