# Twisted stack counts from the coarse comparison and localized traces

The module proves [`FiniteTypeDMStatement`](FiniteTypeDM.md), the coarse
scheme form of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1,
Propositions 8.1.6 and 8.1.13, pp. 136–140, with the variation in degree.
The theorem `finiteTypeDM_of_traces` derives the statement from three
statements: [`DMComparisonStatement`](DMComparison.md),
[`FiniteTypeTraceStatement`](FiniteTypeTrace.md) and
[`FiniteTypeLatticeStatement`](FiniteTypeLattice.md). The comparison is
used for coefficients in \(\overline{\mathbf Q}_\ell\), which lies in
`Type`, and for coefficients in the field \(K\) of the statement, which
lies in `Type v`; the theorem therefore takes it at both universe levels.
The theorem `finiteTypeDM` applies it to the Library proofs `dmComparison`
([`DMComparisonProof`](DMComparisonProof.md), at both universe levels),
`finiteTypeTrace` ([`FiniteTypeTraceProof`](FiniteTypeTraceProof.md)) and
`finiteTypeLattice` ([`FiniteTypeLatticeProof`](FiniteTypeLatticeProof.md)).
No property of stack cohomology enters: the compact support data \(E\)
are only passed on to the two trace statements.

Fix the finite field \(k\), the data \(E\) with `AgreesOnSeparated` and
`HasLocalization`, the stack \(D\) with `IsDMWithQuasiCompactDiagonal`,
the coarse map \(\pi\) to \(X\), the action \(a\) of \(G\) on \(X\) and the
`GeometricStackAction` \(A\). Write \(c\) for the component projection and
\(\sigma\) for geometric Frobenius on \(G(\bar k)\). For \(n>0\),
`DegreeTwists k G a n` is the coarse twist groupoid in degree \(n\) and
`A.Twists n` the twisted stack groupoid.

## Comparison in one degree

`stackFinite` turns finiteness of all coarse twist groupoids in positive
degree into finiteness of all `A.Twists n` in positive degree: this is the
first part of the conclusion of `DMComparisonStatement` in each degree.

`stackMass_eq` fixes \(n>0\) with finite coarse twists, a field \(K\) of
characteristic zero and a \(\sigma\)-invariant character
\(\chi:G(\bar k)\to K^\times\). `DMComparisonStatement` identifies the
weighted cardinality of `A.Twists n`, with weight \(\chi\) of the label,
with the weighted cardinality of `DegreeTwists k G a n` for `twistWeight`.
Both `GeometricStackAction.degreeMass` and `degreeMass` multiply these
by the same factor \(|(\ker c)^{\sigma^n}|\), so
\[
M_n^{\mathrm{stack}}(\chi)=M_n^{\mathrm{coarse}}(\chi).
\]
Finiteness is a proposition, so the masses do not depend on which proof
of finiteness is used.

## Finite type group and scheme

Assume that \(G\) and \(X\) are quasi-compact. The first part of
`FiniteTypeTraceStatement` for \(E\), \(G\), \(X\) and \(a\) gives
finiteness of every coarse twist groupoid in positive degree and, for each
invariant component character \(\kappa\), automorphisms \(F\) of the
character spaces of \(\kappa\circ c\) restricting geometric Frobenius such
that the coarse mass \(M_n^{\mathrm{coarse}}(\kappa\circ c)\) is the
alternating trace of \(F^n\) for every \(n>0\). `stackFinite` gives
finiteness of the stack twists, and `stackMass_eq` with
\(K=\overline{\mathbf Q}_\ell\), a field of characteristic zero, replaces
the stack mass by the coarse mass; the same \(F\) serves. No
separatedness is needed, since `FiniteTypeTraceStatement` assumes none.

## Lattice quotients

Assume that the component group is finitely generated, that the geometric
stabilizers on \(X\) are quasi-compact, and that \(q:G\to Q\) and
\(r:X\to Y\) are the represented quotients by the lattice \(L\).
`FiniteTypeLatticeStatement` for \(E,G,Q,L,q,X,Y,a,r\) gives an action
\(b\) of \(Q\) on \(Y\) with `IsActionMap a b q r`, finiteness of every
coarse twist groupoid in positive degree, and its first formula: for every
\(e:\overline{\mathbf Q}_\ell\simeq K\) and every invariant character
\(\chi\) trivial on \(L(\bar k)\), an invariant component character \(\xi\)
of \(Q\) inducing \(\chi\) through \(e\), and automorphisms \(F\)
restricting geometric Frobenius on the character spaces of \(\xi\circ d\)
on \(Y\), with \(M_n^{\mathrm{coarse}}(\chi)\) equal to \(e\) of the
alternating trace of \(F^n\) for all \(n>0\). The proof keeps \(b\),
\(\xi\) and \(F\), obtains finiteness of the stack twists from
`stackFinite`, and replaces the stack mass by the coarse mass with
`stackMass_eq` in \(K\). The field \(K\) has characteristic zero because
\(e^{-1}:K\to\overline{\mathbf Q}_\ell\) is a ring homomorphism into a
field of characteristic zero (`RingHom.charZero`). The degree one clause of
`FiniteTypeLatticeStatement`, on torsion twist classes, is not used.
