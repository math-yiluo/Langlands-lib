# Inverses of Arthur's normalized Weyl operators on the split classical groups

The theorem `splitBCArthurInverse` proves `SplitBCArthurInverseStatement`,
the inverse case of AGIKMS, Proposition 1.7.2, for $\mathrm{Sp}_{2n}$ and
$\mathrm{SO}_{2n+1}$. Under the stated hypotheses, including multiplicativity
and $R_{Q\mid Q}=1$ for the same-Levi operators, applying the operators for
$w$ and then $w^{-1}$ recovers the value of the original section at every
group element.

The proof applies `splitBCArthurInverse_of_inputs` to two theorems.
The inverse law `classicalModelInverse` from `ClassicalModelInverseProof`
provides the matrix model identity for the split groups by its first
conjunct. The theorem `splitBCNormalizedConjugation` from
`SplitBCNormalizedConjugationProof` supplies the conjugation relation
needed to apply this identity to Arthur's operators at the given unramified
twist. The [reduction](SplitBCArthurInverseReduction.md) explains how the
pullbacks of the parabolics determine the instances of conjugation,
multiplicativity and the identity law used in the proof.
