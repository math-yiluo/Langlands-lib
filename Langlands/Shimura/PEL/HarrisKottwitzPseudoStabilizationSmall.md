# Harris trace comparison for small realizations

`harrisKottwitzPseudoStabilization_small` proves the pseudo-stabilization
statement for division data and real Hilbert realizations in `Type`,
assuming inner-twist covolume invariance and finite congruence-volume
order independence.

The theorem applies the central averaging reduction to
`harrisKottwitzCentrallyCovariantComparison_small`. Central averaging
gives tests covariant under the full real centre with the same stable
orbital comparison and the needed traces.

The centrally covariant comparison chooses a compact open finite level
of the given finite representation, with finite Haar measure normalized
to give it volume one. Use the Hilbert decomposition on the compact
canonical quotient and choose a real column for each eligible summand.
The dual infinitesimal character leaves a finite set of columns. A
finite Hecke operator isolates the specified finite representation, and
the compact trace comparison equates the two sums of traces on its
columns. The infinitesimal class formula then identifies each column
sum with the multiplicity-weighted sum in the statement.

The geometric comparison in Kottwitz's *On the λ-adic representations
associated to some simple Shimura varieties* (1992, Lemma 4.1, p. 660)
follows the calculation leading to (9.6.5) in *Stable trace formula:
elliptic singular terms* (1986, p. 395), which uses a product of local
centralizer signs. The comparison used here keeps the finite part as a
conjugacy class and stabilizes at the real place. The common sign on
the real classes follows from the equal root multiplicities of a
rational element of the division algebra.
