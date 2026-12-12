# Finite-order and topologically unipotent parts of an integral matrix

`IsTopologicalJordanDecomposition p g s u` says that \(g=su\), that \(s\)
and \(u\) commute, that \(s\) has finite order prime to \(p\), and that
\(u^{p^j}\) tends to the identity. A common prime-to-\(p\) exponent
gives a sequence of powers of \(g\) converging to the finite-order part
of either decomposition, proving uniqueness. Taking powers preserves the
decomposition. Membership of \(g\) in a closed subgroup is equivalent to
membership of both parts, because \(s\) is a limit of powers of \(g\).

`exists_integral_topologicalJordanDecomposition` gives the decomposition with
both parts integral when \(g\) belongs to the integral subgroup of
\(\mathrm{GL}_{r+1}(F)\) and \(p\) is the residue characteristic. Write the
order of the residue matrix as \(p^k m\) with \(p\) prime to \(m\). Iterating
the \(p\)-th power of \(g^{p^k m}\) sends it through the positive principal
congruence levels, so \(g^{m p^j}\) tends to one.

Compactness gives a cluster point \(s\) of the sequence
\(g^{p^{\varphi(m)j}}\). These powers commute with \(g\), and their
\(m\)-th powers tend to the identity. For a fixed open subgroup and a
sufficiently large \(j\), \(g^{m p^j}\) lies in the subgroup. Euler's
congruence then implies that
\((g^{p^{\varphi(m)i}})^{-p^j}g^{p^j}\) lies there for every \(i\).
The subgroup is closed, so \((s^{-1}g)^{p^j}\) lies there too. The
principal congruence subgroups are cofinal at one, giving the required
convergence for \(u=s^{-1}g\).

This is the decomposition of Kazhdan, *On lifting* (1984), Lemma 2 in
the proof of Lemma 3.2, p. 226, used by Kazhdan–Patterson, *Towards
a generalized Shimura correspondence* (1986), Theorem 5.2.
