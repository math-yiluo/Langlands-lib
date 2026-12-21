# Restricting the final reflection at zero

`Langlands.Endoscopy.CoTempered.MainDiagram.outerDescent` proves
[`OuterDescentStatement`](OuterDescent.md). Write $i_s,i'_s$ for the two
inclusions, $B_s$ for the operator on the finer induction and $M_s$ for
the maximal parabolic operator. The theorem gives
$$
 B_0 i_0 = i'_0 M_0,\qquad e_D B_0 i_0 = i_0 e_O M_0
$$
where the second equality assumes $e_D i'_0 = i_0 e_O$.

## From the integrals to a punctured neighborhood

`outerDescent_of_rawContinuation` takes
[`RawContinuationStatement`](RawContinuation.md) as a hypothesis.
`outerDescent` supplies its proof
[`rawContinuation`](RawContinuationProof.md). The common convergence
region, comparison of quotient measures and regularity of the raw
coefficients allow this theorem to continue the restriction identity to
a punctured neighborhood of zero. We use the same multiplier $c$ in
both slots. Thus `Fiber.RawComparison` supplies, for each $s$ there,
raw maps satisfying
$$
 M_s = c(s) J_s,\qquad B_s = c(s) J_{0,s},\qquad
 J_{0,s} i_s = i'_s J_s.
$$
By linearity of $i'_s$ we obtain
$$
 B_s i_s = c(s) J_{0,s} i_s = c(s) i'_s J_s = i'_s M_s .
$$
This calculation needs neither division by $c(s)$ nor a formula for the
raw maps at zero.

## Specialization and pairing

`includeImage_comm_of_rawComparison` tests the difference of the two
outputs at zero against every algebraic linear functional $\ell$ on the
target of $B_0$. These tests separate points by
`Module.forall_dual_apply_eq_zero_iff`. For $f$ in the source of $M_0$,
let $S_s$ and $T_s$ be the source and bottom charts. The scalar functions
$$
 s \longmapsto \ell(T_s B_s i_s S_s f),\qquad
 s \longmapsto \ell(T_s i'_s M_s S_s f)
$$
agree on the punctured neighborhood by the calculation above. Both are
continuous at zero by hypothesis. Uniqueness of limits along the punctured
neighborhood filter of zero in $\mathbb C$
(`tendsto_nhds_unique_of_eventuallyEq`) gives equality of their values at zero.
Since $S_0$ and $T_0$ are identity maps, this proves the required equality
for each test, hence $B_0 i_0 f = i'_0 M_0 f$. Applying $e_D$ and using
compatibility at $M_0 f$ gives the paired identity.

## Source and scope

The paired equality models the restriction to $I_{P'}(\pi_{M'})$ in the
$u=u_t$ case of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, proof of Lemma
6.2.1, pp. 104–105, especially the penultimate display on p. 105
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

That passage cites Kaletha–Mínguez–Shin–White, *Endoscopic classification
of representations: inner forms of unitary groups*, §2.7, Lemma 2.7.2
(`kmsw-1409-3731`, `chap2.tex`, SHA-256
`dedd97eb17e333de5d686d591965626a2e6d05248d2b13a90ad61fbb2cb9cd51`).
The lemma labelled `lem:lirdesc2` treats a trivial Weyl image for the
outer Levi. The factorization under induction in stages in `lem:l1`
of the same section explains the comparison of normalized operators
more generally. Here the common normalizer and the compatibility of the
extensions are explicit hypotheses. The proof stops at the restriction
identity, before the scalar action on an irreducible constituent.
