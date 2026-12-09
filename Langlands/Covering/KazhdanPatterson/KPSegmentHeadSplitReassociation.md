# Reassociation of two segment cosocle splits

Let \(L\) be a quotient of \(X \times Y\) and a subrepresentation of
\(Y \times X\), and let \(U\) have the corresponding relations to \(X\)
and \(Z\). Suppose \(M\) realizes the irreducible product of \(Y\) and \(Z\)
in both orders, and \(W\) realizes the irreducible product of \(Y\) and \(U\)
in both orders.

`KPSplitPairHeadFor` expresses the transfer at a fixed outer character
from the head of \(X \times M\) to the head of \(L \times Z\).
For any realizations of the two orders of \(X,M\) at that character, the
head hypothesis identifies \(W\) as the irreducible head of \(X \times M\)
when \(W\) is its quotient.
`KPProductCalculus.isIrreducibleHead_of_splits` uses
`reassociate_reverseQuotient_left` to exhibit \(W\) as a quotient of
\(X \times M\) at the same outer character. Its head hypothesis upgrades
that quotient to the irreducible head. Associativity realizes
\(X \times M\) as \(X \times Y \times Z\) and gives a surjection to
\(L \times Z\). Finite length and the nonzero target transfer the head
to \(L \times Z\). The argument uses multiexactness and associativity as
in Proposition 5.2(1) and (4) and supplies a conditional step of the
overlapping case of Proposition 7.4. [Kaplan, Lapid, and Zou](https://doi.org/10.1090/ert/659)
