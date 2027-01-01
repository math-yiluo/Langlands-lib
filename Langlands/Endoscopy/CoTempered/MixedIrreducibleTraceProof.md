# The twisted character identity for a single mixed block

`mixedIrreducibleTrace` proves the twisted character identity for
\(\psi_0=\phi_0\boxtimes S_2\) in the setting of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §4.1, pp. 79–80
and Proposition 4.5.1, p. 94. The proof works directly on the general
linear group. It applies `mixedIrreducibleTrace_of_reversal` to
`TwistedAubert.cuspidalReversal` and `MixedOperators.rectangleQuotients`.

For a single mixed block, the Langlands labels of the source and its swap
are the two transposed rectangles on the same supercuspidal line.
`MixedOperators.rectangleQuotients` supplies a word \(W\) of length \(2a\)
and spanning surjections for the ordered standard modules in the two
orders. It also gives a spanning surjection from the reversed induction
onto the swapped head. In the reduction the parameter parity identifies
opposite positions as a pinned pair and gives
\(\mathrm{MixedCross.sign}=(-1)^a\).

The word has equal block ranks. For such a paired word the cuspidal
reversal comparison gives actions
fixing all Whittaker functionals in both orders and identifies the
terminal quotient of the first induction with the second. In degree
\(m=2a-1\) the signed operator corresponds to \((-1)^m(-1)^a\) times
the action in reverse order. The spanning property and the Whittaker
normalizations pass the actions to the standard modules and their heads.
The surjection on terminal quotients and the spanning property for the
swapped head then give this same operator relation on the nonzero
ordinary terminal comparison for the source head.

The signed trace formula in the reduction contributes the Euler factor
\((-1)^m\), leaving \((-1)^a\). Terms above the support degree vanish, so
the sum can be taken through degree \(N-1\) as in the statement. This gives
the identity for each Haar measure and Schwartz–Bruhat function in the
definition of `MixedIrreducibleTraceStatement`.
