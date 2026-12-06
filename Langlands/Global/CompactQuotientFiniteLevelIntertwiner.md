# Localizing a real intertwiner to a finite-level slice

Let \(G\) and \(A\) be topological groups and let \(X=\Gamma\backslash(G\times A)\)
be compact with Borel measure \(\mu\). For an open subgroup \(K\subseteq A\)
and \(b\in A\), the slice \(S_b\subseteq X\) is the image of \(G\times bK\).
`exists_finiteLevelL2Restrict_ne_zero` says that a nonzero class in
\(L^2(X,\mu)\) has nonzero restriction to some \(S_b\). The open slices cover
\(X\), so finitely many suffice. Almost-everywhere vanishing on each of those
slices would give almost-everywhere vanishing on \(X\).

Suppose that \(X\) is also Hausdorff, with a finite regular Borel measure
\(\mu\) invariant under right translation, and that \(A\) is second countable
and has a basis of compact open subgroups at the identity.
`exists_finiteLevelAverage_ne_zero` shows that for each nonzero \(f\) there is
such a \(K\) whose probability Haar average \(P_K\) satisfies \(P_K f\ne0\).
Strong continuity gives a neighborhood on which
\(\|R(1,k)f-f\|<\|f\|/2\). Choosing \(K\) inside it gives
\(\|P_K f-f\|\le\|f\|/2\) by the norm bound for the Bochner integral.
The average has \(K\)-fixed image and commutes with the \(G\)-action because
the two factors of \(G\times A\) commute.

`exists_finiteLevelRealIntertwiner` starts with a nonzero bounded
intertwiner \(J\colon V\to L^2(X,\mu)\) for the \(G\)-action. It chooses \(v\)
with \(Jv\ne0\), averages at a compact open level \(K\), and chooses a slice on
which \(P_KJv\) has nonzero restriction. The projection of this slice to
\(\Delta\backslash G\), with
\(\Delta=\{g\in G:\exists k\in K,\ (g,bkb^{-1})\in\Gamma\}\), defines the measure
on the real quotient by pushforward. The level-fixed restriction theorem
puts the restricted operator in the range of the isometric pullback from
that quotient, `finiteLevelSliceL2Pullback`. Restricting the operator's codomain
to this range and composing with the inverse of the pullback gives a bounded
intertwiner, which is nonzero at \(v\). Its equivariance follows from the
translation formulas for restriction, pullback and extension by zero.

This is a consequence of the finite-level slice projection, its
level-fixed \(L^2\) range description, and compact isometric averaging.
