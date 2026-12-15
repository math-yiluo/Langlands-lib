# Holomorphy for a Speh block and a square-integrable block

`Langlands.NormalizedIntertwining.spehDiscretePairHolomorphy` proves
`SpehDiscretePairHolomorphyStatement` from `SpehPairDominationInputs`, the
p-adic case of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989),
Lemma I.6.2 (i), pp. 618–621. For the segment data and matching cuspidal
twist of that statement, the normalized operator interchanging the two blocks
is holomorphic at \(s=(c,c')\) when
\(\operatorname{Re} c+k/2+|t-t'|=\operatorname{Re} c'\).
Here the first block has \(k+1\) copies of the discrete series and \(t,t'\)
are half the respective segment lengths minus one half.

The proof applies `spehDiscretePairReduction` with `spehDiscretePairSimplePole`
and `spehDiscretePairResidue`. The reduction uses strong induction on \(k\).
Given holomorphy for shorter blocks, the first input supplies a regular
presentation after multiplication by a factor with a simple zero along
\(z_0-z_1=c-c'\). Both the cuspidal twist and the real-part condition depend
only on this difference. Thus the second input applies at every nearby point
of the same hyperplane where the presentation is regular, and its value
vanishes there. The reduction uses
`isNormalizedHolomorphicAt_of_simplePole_of_residue` to divide out the
factor and recover a normalized presentation regular at \(s\).
