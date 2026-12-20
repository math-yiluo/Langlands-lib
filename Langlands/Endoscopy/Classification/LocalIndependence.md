# Independence of the local characters

For a local group \(L\), let \(\Theta_c\) be the distribution character of
the chosen model of the admissible irreducible isomorphism class \(c\),
computed with the Haar measure of \(L\).
`LocalIndependenceStatement` asserts that the family
\((\Theta_c)_{c\in L.\mathrm{Irr}}\) is linearly independent over
\(\mathbb C\). It also asserts `B.Independent x` for every packet table
\(B\) and key \(x\), the corresponding independence for functions on the
Schwartz–Bruhat tests.

In the proof of AGIKMS, *Local intertwining relations and co-tempered
A-packets*, Lemma 1.10.2, the distributions in the intertwining relation
are grouped by isomorphism class. Independence then allows comparison of
the coefficient of each \(\Theta_c\). Repeated occurrences of one class
contribute to a single coefficient. This formulation isolates the
independence step for the local groups in the packet table. It imposes
no multiplicity condition on a packet.
