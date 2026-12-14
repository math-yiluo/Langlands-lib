# The regular character of a discrete series modulo the split component

`Langlands.RealReductive.discreteSeriesRegularCharacter` proves
`DiscreteSeriesRegularCharacterStatement` for a linear real reductive group
`R`. Under the inner type hypothesis, let $\pi$ be an irreducible discrete
series modulo $A_G$ with split character $\chi^{-1}$ and central character
$\omega$. For the given Haar measure on ${}^0G$, the character is represented
by a function $\Theta$ continuous on the regular set. For every test function
of type $\chi$, its product with $\Theta$ on ${}^0G$ is integrable and the
integral gives the trace. Moreover $\Theta(zg)=\omega(z)\Theta(g)$ for all
$z\in Z(G)\cap{}^0G$ and $g\in{}^0G$.

## Proof

Apply [`discreteSeriesRegularCharacterReduction`](DiscreteSeriesRegularCharacterReductionProof.md)
to `Langlands.Archimedean.harishChandraRegularCharacter`. The reduction uses
the inverse split character to pass irreducibility to the restriction to
${}^0G$. This restriction is unitary by the discrete series assumption.
Harish-Chandra regularity applies there with the exponential charts of
`R.zeroReductive`. The reduction compares the regular sets and restricts
the test functions to obtain the trace identity. Finally, each element of
$Z(G)\cap{}^0G$ is central in ${}^0G$ and acts by the scalar $\omega(z)$,
so central covariance on ${}^0G$ gives the asserted transformation law.

## References

For the group ${}^0G$, see N. R. Wallach, *Real Reductive Groups I* (1988),
§2.2.2, p. 48. For the trace distribution and regularity, see §§8.1.1–2,
pp. 290–292, and Theorem 8.4.1, p. 311. For the connected case, see
A. W. Knapp, *Representation Theory of Semisimple Groups* (1986), Theorems
10.2 and 10.36, pp. 334 and 372. The Lean proof uses the unitary character
form of regularity through the theorem cited above.
