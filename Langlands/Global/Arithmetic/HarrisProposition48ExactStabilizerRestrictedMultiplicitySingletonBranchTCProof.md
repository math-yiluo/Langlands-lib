# The totally complex restricted exact-stabilizer singleton branch with multiplicity

`Langlands.Global.Harris.proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTC`
proves `Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTCStatement.{uF, uV}`
at independent universes `uF` for the local fields in `Proposition48Problem` and
`uV` for the representation carriers.
[Statement](HarrisProposition48MultiplicityStatement.md)

The proof applies
`proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionTC.{uF, uV}`
to `proposition48InducedParameterRegularHighestWeight.{uF}` and
`proposition48MultiplicitySingletonDescentSelectionTC.{uF, uV}`. The first
supplies regular highest weight from the induced complex-place parameters.
The second selects a cyclic descent that weakly induces the original character.
The reduction concludes the target with the totally complex forms of rigidity,
isobaric invariance, stable descent and restricted supercuspidal descent B5r.
[Regular highest weight](HarrisProposition48RegularHighestWeightProof.md)
[Descent selection](HarrisProposition48MultiplicitySingletonDescentSelectionProof.md)
[Reduction](HarrisProposition48ExactStabilizerMultiplicitySingletonReductionTCProof.md)

The singleton case is in Harris, *The local Langlands conjecture for GL(n) over a
p-adic field, n < p*, Invent. Math. 134 (1998), Proposition 4.8, printed
pp. 202–203. It invokes the descent argument in Lemma 1.6, printed pp. 188–189.
Condition (4.12) is in the proof of Lemma 4.7, printed p. 204. The registered
source `harris-1998-local-langlands` has SHA-256
`7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.

The descent with multiplicity follows Henniart, *Sur la conjecture de Langlands
locale pour GL_n*, J. Théor. Nombres Bordeaux 13 (2001), §5.5 and §§5.9–5.12,
printed pp. 178–179 and 180–182. The registered source
`henniart-2001-langlands-locale-gln-jtnb` has SHA-256
`c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`.
