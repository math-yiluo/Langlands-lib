# Proof by cutting central-character tests

`Langlands.Stabilization.Ordinary.Local.finitePlaceGermLifting` proves
`Langlands.Stabilization.Ordinary.Local.FinitePlaceGermLiftingStatement`
(module `Langlands.Stabilization.Ordinary.Local.FinitePlaceGermLifting`).
Besides the definitions of `LocalTestData` and its orbital integrals, it
uses `rowsNear_of_invariants` from
`Langlands.Endoscopy.Weighted.ShiftTransport` and `dualMap_eval` and
`RowsNear.transfer_vanishing` from
`Langlands.Endoscopy.Weighted.OrbitalGermProof`.

## Clopen cuts

The private lemma `orbital_eq_of_agree` shows that two tests whose
\(i\)-th components agree on the conjugacy class of a strongly regular
\(x\) have the same normalized orbital integral at \((i,x)\): their
restrictions to the quotient by the centralizer coincide, so the
classical integrals coincide, and `Measures.normalized_eq_iff` passes to
the normalized integrals.

For a clopen \(U\subseteq Y\), `finitePlace_cut` chooses a representative
of a source test class and multiplies each component by the indicator of
\(\pi_i^{-1}(U)\). The preimage is clopen since \(\pi_i\) is continuous,
so local constancy is preserved (`LocallyConstant.indicator`). Invariance
of \(\pi_i\) under the central group preserves the central-character
equivariance, and the same compact set still bounds the support modulo
the center. Conjugation invariance of \(\pi_i\) makes the cut equal to
the original test on every conjugacy class over \(U\) and zero on every
conjugacy class outside \(U\). By `orbital_eq_of_agree`, each orbital
evaluation of the cut class agrees with that of the original class over
\(U\) and is zero elsewhere.

## Vanishing of the transfer of a cut

The private lemma `transfer_cut_zero` takes a transfer \(T\) with a
determining matching whose rows have support over the invariant of their
target (`MatchedInvariants m p q id`). Suppose every evaluation of
\(Ta\) at a target index over \(U\) vanishes, and \(b\) is the cut of
\(a\) at \(U\). By `dualMap_eval`, the evaluation of \(Tb\) at a target
index \(k\) of the regular locus is the finite row sum of source
evaluations of \(b\). If \(q(k)\in U\), every index in the support of
the row lies over \(U\), so the row sum is the evaluation of \(Ta\) at
\(k\), which is zero. If \(q(k)\notin U\), every summand is zero.
Determination gives \(Tb=0\).

## The equivalence

Assume first that every \(T_j f_c\), \(c\in S\), lies in the vanishing
space at \(c\). Fix \(c\in S\). For each of the finitely many \(j\) there
is a neighborhood of \(c\) over which the target evaluations of
\(T_jf_c\) vanish. Intersect these neighborhoods with the complement of
the finite, hence closed, set \(S\setminus\{c\}\), and choose a clopen
neighborhood \(U\) of \(c\) inside the intersection
(`isTopologicalBasis_isClopen`, using that \(Y\) is locally compact,
Hausdorff and totally disconnected). The cut \(b_c\) of \(f_c\) at \(U\)
lies in every transfer kernel by `transfer_cut_zero`. Over the open set
\(U\ni c\) its evaluations equal those of \(f_c\), so \(b_c-f_c\)
vanishes near \(c\). Over the open complement of \(U\), which contains
every other \(d\in S\), its evaluations vanish, so \(b_c\) vanishes near
\(d\). Sum the classes \(b_c\) over \(c\in S\) and take a test function
\(g\) representing the sum. Then every \(T_j[g]=0\), and at each \(d\in S\)
the difference \([g]-f_d\) is a sum of members of the vanishing space at
\(d\). The empty sum covers the case \(S=\varnothing\).

Conversely, let \(g\) satisfy the second condition. For \(c\in S\) the
matched invariants give `RowsNear` from the source class filter at
\(c\) to the target class filter at \(c\) (`rowsNear_of_invariants` with
the identity map). With the detection hypothesis,
`RowsNear.transfer_vanishing` sends \([g]-f_c\) to the vanishing space
of \(B_j\) at \(c\). Its image is \(-T_jf_c\), so \(T_jf_c\) lies in that
space.

## Scope

The proof uses the topology of the finite place through the clopen
preimages of \(Y\), the definitions of the orbital integrals and the
linear algebra of matchings. It uses no weighted stabilization, no
trace formula and no induction hypothesis of the stabilization, and no
bound on the dimension of a local test quotient.
