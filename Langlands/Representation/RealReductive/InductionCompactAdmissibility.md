# Compact admissibility of induction with finite-dimensional coefficients

`ParabolicPair.isAdmissibleLC_normalizedInductionRep` proves compact admissibility for the Hilbert completion of normalized induction when the inducing space is finite-dimensional. It applies in particular to the finite-dimensional unitary inducing coefficients of minimal principal series.

The inclusion of the completion into the ambient \(L^2(K)\) with coefficients intertwines the action of \(K\) with left translation. The proof checks this on the dense image of the smooth induced vectors, where the inclusion is restriction to \(K\).

For an intertwiner from a finite matrix representation \(\tau\), evaluate the \(L^2\) images of its coordinate basis using measurable representatives. Extending those values linearly gives a pointwise map \(q(k)\) on the matrix representation space. For each fixed \(g\), equivariance on the basis makes \(q(gk)\tau(g)=q(k)\) almost everywhere in \(k\). The coefficients of \(q(k)\tau(k)\) are therefore almost everywhere invariant under each left translation. Fubini gives a point \(k_0\) at which translation invariance holds for almost every \(g\). Right invariance of Haar measure then makes each coefficient almost everywhere constant.

These constants depend linearly on the intertwiner, by uniqueness of the almost everywhere value. They determine the intertwiner because each \(\tau(k)\) is invertible. This gives a linear injection into finitely many copies of the inducing coefficient space, proving finite dimensionality of the multiplicity space.

This is the compact-picture form of Frobenius reciprocity for \(K\): an intertwiner from \(\tau\) into the induced representation is determined by finitely many vectors of the inducing space. Knapp, *Representation Theory of Semisimple Groups* (1986), introduces the compact picture in §VII.1 (printed p. 169) and proves admissibility of the induced representations in Proposition 8.4 (printed pp. 207–208); Wallach, *Real Reductive Groups I* (1988), 5.2.1–5.2.2 (printed pp. 140–141), treats the same finiteness in the compact picture. The Lean proof is a direct measure-theoretic version of this argument.
