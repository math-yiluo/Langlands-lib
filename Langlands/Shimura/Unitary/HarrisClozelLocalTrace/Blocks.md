# Splitting the trace using compact subgroup averages

`Splitting` starts with idempotents \(e_x\) ordered by a well-founded total
comparison. Each \(x\) has a finite list \(L_x\) of earlier indices. The
idempotents on this list commute with one another and with \(e_x\). For each
\(y\) earlier than \(x\), some \(z\in L_x\) satisfies
\(e_xe_ze_y=e_xe_y\) and the equality in the opposite order.

Set \(Q_x=e_x\prod_{z\in L_x}(1-e_z)\). Each factor removed annihilates
\(Q_x\) on both sides. Inserting \(e_z\) in an overlap now proves pairwise
orthogonality. Well-founded induction shows that if every \(Q_x A\) is
zero then every \(e_x A\) is zero. Consequently, if the \(e_x\) separate
operators and only finitely many \(Q_x A\) can contribute, their sum is \(A\).

For admissible representations, `avg` is a compact open subgroup average.
It is a finite-rank idempotent by admissibility. Normalization gives
commutation, and the inclusion \(Z\subseteq UW\) gives
\(e_Ue_Ze_W=e_Ue_W\) by averaging the constant compressed action of \(Z\).
Conjugates of a nonzero average separate vectors by irreducibility and the
orbit span theorem. `Splitting.trace_formula` applies the operator identity
to an integrated test followed by an endomorphism. In a basis of each
finite-dimensional range, the trace is a finite sum of matrix coefficients,
so integration may be taken outside each block trace.

## Origin

This is an internal step of the [local trace proof](../HarrisClozelLocalTraceProof.md).
The application is the regular-set nonvanishing used in L. Clozel, *Représentations
galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), proof of Proposition 4.11, printed pp. 129–130
after (4.21). The auxiliary argument here is derived directly for that application.
