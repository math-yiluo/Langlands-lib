# Uniform Jacquet lower bound for the socle of a forward cosocle product

`KPForwardSegmentSocleUniformBoundAt` concerns the product of the
cosocles of two intervals on one cuspidal line in precedence order.
The uniform Jacquet length of its irreducible socle is at least
\(\binom{a+b}{b}-\binom{a+b}{j}\), where \(a,b\) are the two
interval lengths and \(j\) is the intersection length.

The proof inducts on \(a+b\). Removing the terminal member of the first
interval decreases the intersection length when it is positive and
separates the shortened pair when it is zero. Removing the terminal
member of the second interval leaves the intersection intact. That
peel contributes when the right endpoints differ by at least two.
The two singleton factors have different scalar power values, so the
Jacquet length bounds from the two embeddings add. Pascal's recurrence
gives the claimed binomial difference.

The argument uses the peeling and Jacquet estimates in Lapid–Mínguez,
Appendix A, Lemma A.9, with terminal cuts for the descending cosocle
factors. The uniform product counts and segment Jacquet modules use
Kaplan–Lapid–Zou, Propositions 5.7 and 7.2.
