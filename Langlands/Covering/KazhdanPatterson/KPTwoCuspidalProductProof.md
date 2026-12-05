# Proof of the two-cuspidal product criterion for Kazhdan–Patterson covers

`kpTwoCuspidalProduct` proves `KPTwoCuspidalProductStatement` (module
`KPTwoCuspidalProductStatement`). This is Proposition 6.10 of Kaplan, Lapid and Zou,
"Classification of irreducible representations of metaplectic covers of the general linear group
over a non-archimedean local field", Represent. Theory 27 (2023), printed p. 1081. For
irreducible quasicuspidal genuine representations \(\rho_1, \rho_2, \rho\) of Kazhdan–Patterson
covers of \(\mathrm{GL}_{r_1}(F), \mathrm{GL}_{r_2}(F), \mathrm{GL}_r(F)\), let \(\tau\) be any
realization on the covered two-block Levi of a metaplectic tensor product
\((\rho_1 \otimes \rho_2)_\omega\) (Kaplan, Lapid and Zou, (4.8), printed p. 1066; \(\tau\) is
irreducible). Write \((\rho_1 \times \rho_2)_\omega\) for the normalized parabolic induction of
\(\tau\) to the ambient cover (§5.2, printed p. 1069). Then:

1. if \(r_1 \ne r_2\), the induced product \((\rho_1 \times \rho_2)_\omega\) is irreducible;
2. if \(r_1 = r_2\), it is irreducible unless \(\rho_1\nu^s\) is weakly equivalent to
   \(\rho_2\) for some real \(s\);
3. there is a real \(s_0 > 0\) such that, for every real \(s\), the induced product
   \((\rho \times \rho\nu^s)_\omega\) of any realization of any \((\rho \otimes \rho\nu^s)_\omega\)
   (every lifting datum and character \(\omega\)) is reducible exactly when \(s = \pm s_0\).

## The proof

The proof is a single application of the reduction `kpTwoCuspidalProduct_of_inputs` (module
`KPTwoCuspidalProductFromInputs`). That reduction derives the statement from the metaplectic
tensor product existence and uniqueness proposition `KPMetaplecticTensorProductStatement` and the
seven propositions of `KPTwoCuspidalProductInputStatements`. Each of them is supplied by its
proved form in the Library:

| Input proposition | Proof | Module |
| --- | --- | --- |
| `KPMetaplecticTensorProductStatement` | `kpMetaplecticTensorProduct` | `KPMetaplecticTensorProductProof` |
| `KPTwoBlockCuspidalReducibilityStatement` | `kpTwoBlockCuspidalReducibility` | `KPTwoBlockCuspidalReducibilityProof` |
| `KPTwoBlockWeylConjugateStatement` | `kpTwoBlockWeylConjugate` | `KPTwoBlockWeylConjugateProof` |
| `KPMetaplecticTensorProductFactorsStatement` | `kpMetaplecticTensorProductFactors` | `KPMetaplecticTensorProductFactorsProof` |
| `KPTwoBlockSwapIrreducibilityStatement` | `kpTwoBlockSwapIrreducibility` | `KPTwoBlockSwapIrreducibilityProof` |
| `KPCuspidalSquareIrreducibilityStatement` | `kpCuspidalSquareIrreducibility` | `KPCuspidalSquareIrreducibilityProof` |
| `KPCuspidalReducibilityPointExistenceStatement` | `kpCuspidalReducibilityPointExistence` | `KPCuspidalReducibilityPointExistenceProof` |
| `KPCuspidalReducibilityPointUniquenessStatement` | `kpCuspidalReducibilityPointUniqueness_of_integerRatio kpIntegerRatioIrreducibility` | `KPPositiveReducibilityPointComparison`, `KPIntegerRatioIrreducibility` |

The first three inputs after the tensor product proposition give part 1 and part 2: a reducible
product forces equal block sizes and an outside normalizer element, Weyl conjugation exchanges
the factors, and recovery of the factors up to weak equivalence produces the real twist. The
last four inputs give part 3: swap invariance reflects a reducible parameter \(s\) to \(-s\),
the square \((\rho \times \rho)_\omega\) is irreducible, a positive reducibility point exists, and
any two positive reducibility points agree.

The last input is not proved directly. `kpCuspidalReducibilityPointUniqueness_of_integerRatio`
(module `KPPositiveReducibilityPointComparison`) reduces it to `KPIntegerRatioIrreducibilityStatement`:
for a real \(s\) and a positive integer \(k\), the numbers \(s\) and \(s(k + 1)\) are not both
positive reducibility points of \(\rho\). The reduction handles a non-integer ratio of two
points directly, following Lapid and Mínguez, Appendix A, Lemma A.3, as Kaplan, Lapid and Zou
do in §7.1 (printed p. 1082). The integer-ratio case is `kpIntegerRatioIrreducibility` (module
`KPIntegerRatioIrreducibility`).

The theorem uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
