# Surjectivity in Henniart's numerical local Langlands theorem

Module `Langlands.Correspondence.HenniartNumericalSurjectivityProof`.

## Statement proved

`Langlands.Henniart.numericalSurjectivity : NumericalSurjectivityStatement.{uK, uW, uV}`,
with no hypothesis, for independent universe levels `uK` (the `p`-adic fields), `uW` (the
carriers of the Weil representations) and `uV` (the carriers of the supercuspidal
representations). The statement `NumericalSurjectivityStatement` is in
`Langlands.Correspondence.HenniartNumericalStatement`: for every prime `p`, every `p`-adic
field `K`, every rank `n ≥ 1` and every map from irreducible Weil classes of rank `n` over
`K` to supercuspidal classes of `GL_n(K)` satisfying `IsNumericalInjection`, the map is
surjective. This is the second assertion of Henniart (1988), Théorème 1.2.

## Proof

The theorem `numericalDescent` (module `Langlands.Correspondence.HenniartNumericalDescentProof`)
proves, from five inputs, the agreement of the counts up to every slope, numerical
surjectivity and the equality of the orbit counts; `numericalSurjectivity` is the second
component of this conclusion. The inputs are supplied as follows.

1. The supercuspidal upper bound: `supercuspidalStratumUpperBound`
   (`Langlands.Correspondence.HenniartGLUpperBoundProof`).
2. The Laumon–Deligne count: `laumonDeligneCount_of_ladicTwistBijection`
   (`Langlands.Correspondence.HenniartLaumonDeligneFromFourier`) applied to Laumon's
   twist-equivariant ℓ-adic rank shift `laumonLadicTwistBijection`
   (`Langlands.Correspondence.HenniartLadicTwistBijectionProof`).
3. Compatible numerical injections: `candidateCompatibleNumericalInjectionsReduction`
   (`Langlands.Correspondence.HenniartCandidateCompatibleInjectionsReductionProof`) applied to
   candidate existence `candidateExistence.{uK, uW, uV, uW, uK}`
   (`Langlands.Correspondence.HenniartCandidateExistenceProof`, Henniart 2000, Théorème 3.1)
   and to the compatibility of the candidate with cyclic base change of prime degree
   `candidateBaseChangeCompatibility.{uK, uW, uV}`
   (`Langlands.Correspondence.HenniartCandidateBaseChangeCompatibilityProof`).
4. The twist bound on Swan conductors: `supercuspidalTwistSwanBound`
   (`Langlands.Correspondence.HenniartTwistSwanProof`).
5. The existence of Artin conductors: `weilArtinConductorExistence`
   (`Langlands.Correspondence.HenniartWeilArtinConductorExistenceProof`).

The universe levels of candidate existence are those that
`candidateCompatibleNumericalInjectionsReduction` asks for: the local-constant universe is
the Weil-carrier universe `uW` and the quotient universe is the field universe `uK`.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## References

- G. Henniart, *La conjecture de Langlands locale numérique pour GL(n)*, Ann. Sci. École
  Norm. Sup. (4) 21 (1988), 497–544, Théorème 1.2.
- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
  p-adique*, Invent. Math. 139 (2000), 439–455, Théorème 3.1.
