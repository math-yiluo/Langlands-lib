# Finite-dimensional compression of the integrated compact action

Let \(P\) be a minimal parabolic pair, \(\widetilde K\) the lifted maximal
compact group of a finite central cover \(\widetilde G\), and \(V\) a
complex Banach space. Given a continuous linear operator \(D\) on
\(C(\widetilde K,V)\), let \(F=\operatorname{ran}D\). The definition
`coverMinimalCompressedAction` sends a compactly supported continuous
test \(b\) and a normalized induction parameter \(\nu\) to

\[
T_\nu(b)v = D\Pi_\nu(b)v \qquad (v\in F),
\]

with values restricted to \(F\). For a left-invariant Borel measure
finite on compact sets, `differentiable_coverMinimalCompressedAction_apply`
shows that \(T_\nu(b)v\) is entire in \(\nu\) for each \(v\). The proof
composes the entire integrated orbit with \(D\) as a continuous linear
map into \(F\).

Suppose \(D\) is idempotent and \(F\) is finite-dimensional. For each
compact parameter set \(Q\), `exists_coverMinimalCompressedAction_near_one`
gives an identity neighborhood \(S\) such that
\(\|T_\nu(b)-1\|<1\) for every \(\nu\in Q\) and every \(b\) supported
in \(S\) with \(\int b\,d\mu=\int |b|\,d\mu=1\). This estimate uses only
that the Borel measure is finite on compact sets.

The proof first shows that the group action compressed as
\(B_\nu(g)v=D\pi_\nu(g)v\) is jointly continuous after evaluation at
each \(v\). Finite dimension gives joint continuity in the operator
norm. Idempotence gives \(B_\nu(1)=1\) on \(F\). Compactness of \(Q\)
then makes \(\|B_\nu(g)-1\|<1/2\) uniformly for \(g\) in \(S\).
Commuting the projection with the Bochner integral and subtracting the
identity using the mass of \(b\) reduces the operator norm bound to the
integral of \(|b(g)|/2\).

This is the uniform Dirac approximation in Bernstein and Krötz,
*Smooth Fréchet Globalizations of Harish-Chandra Modules*, §12.1.5,
Lemma 12.6, adapted to a finite-dimensional range by applying the
projection after the action.
