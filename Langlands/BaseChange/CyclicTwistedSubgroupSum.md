# Sums of twisted class functions over powers of a subgroup

Let \(H\) be a finite group, let \(e \ge 0\), and let \(\rho\) be a
permutation of \(\{0, \dots, e\}\) conjugate to the cyclic shift. Let
\(\Phi\) be a complex function on tuples \(q : \{0, \dots, e\} \to H\)
that is invariant under the twisted conjugation
\(q \mapsto x^{-1}\, q\, (x \circ \rho)\) for every tuple \(x\).
`cyclicTwistedSubgroupSum` shows the following. Suppose two subgroups
\(P\) and \(P'\) of \(H\) have the same order, and each conjugacy class of
\(H\) meets them in the same number of elements. Then the sums of \(\Phi\)
over the tuples with all entries in \(P\) and over those with all entries
in \(P'\) are equal.

This is the finite counting step in the proof of the lemma in
Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, V 7 (printed pp. 872–873). There
\(H = GL(n/e, \mathbb F_q)\), the tuples are the classes of
\(I'/I'_1 \cong GL(n/e, \mathbb F_q)^e\), and \(P\) and \(P'\) are the
standard parabolic subgroups of two block shapes that differ by a cyclic
permutation of their blocks. Waldspurger identifies the twisted orbits
with the conjugacy classes in \(GL(n/e, \mathbb F_q)\) through the
ordered product, citing Carayol, *Représentations cuspidales du groupe
linéaire*, 3.7. He then counts, in each fibre of the
ordered product over an element of the parabolic, the tuples with entries
in that parabolic. The statement here isolates this counting for an
arbitrary finite group and an arbitrary twisted-invariant function. Its
tuple length \(e + 1\) corresponds to Waldspurger's \(e\), so the fibre
count \(|Q|^e\) below is his \(|P(\alpha, \mathbb F_q)|^{e-1}\).

## Proof

A permutation \(\sigma\) with \(\sigma \circ \text{shift} \circ
\sigma^{-1} = \rho\) turns \(\Phi\) into a function \(\Psi(q) =
\Phi(q \circ \sigma^{-1})\), which is invariant under twisted conjugation
by the cyclic shift itself. By `cyclicTupleConjugacy`, two tuples are
twisted conjugate under the cyclic shift exactly when their ordered
products are conjugate. Hence \(\Psi(q) = \varphi(q_0 q_1 \cdots q_e)\)
for the class function \(\varphi(c) = \Psi(1, \dots, 1, c)\).

Reindexing by \(\sigma\) preserves the tuples with entries in a subgroup
\(Q\). Grouping those tuples by their ordered product \(c \in Q\), each
fibre has \(|Q|^e\) elements by `card_cyclicTuples_of_product`, so the
sum over \(Q^{e+1}\) equals \(|Q|^e \sum_{c \in Q} \varphi(c)\).

Finally, a class function \(\varphi\) satisfies
\(\sum_{c \in Q} \varphi(c) = \sum_{c \in H} |\{y \in Q : y \sim c\}|\,
\varphi(c)/|[c]|\), where \([c]\) is the conjugacy class of \(c\). The
hypotheses on \(P\) and \(P'\) make both factors agree.
