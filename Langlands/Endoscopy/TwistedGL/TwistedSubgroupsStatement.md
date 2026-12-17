# Matrix subgroups in the twisted GL comparison

`TwistedSubgroupsStatement` gives the group calculation underlying AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§3.3 pp. 67–69 and §3.4 pp. 69–70, especially the proof of Lemma 3.4.1(1–2).
It is a statement, with no proof in this file. The twist is `glTwist c n hc`
for a field automorphism $c$ with square one, including the identity. The
calculation is algebraic and requires no continuity hypothesis.

## The twist and standard subgroups

The pinned conjugate inverse transpose sends each standard parabolic,
its unipotent radical and its block diagonal Levi to the corresponding
subgroup for the reversed list of sizes. On Levi tuples it reverses the
list and applies the pinned twist of the corresponding smaller rank on
each entry. The signs coming from the offset of a block occur twice and
cancel in the diagonal block.

The statement also specifies the representative. Write $t(u)$ for
`NormalizedIntertwining.titsLift F u`. For the reversal $r$ of the
coordinates it asserts $\theta(t(u))=t(rur)$. The sign convention is
important here. With zero-based indices, let $d_j$ count inversions of
$u$ starting at $j$. The inversions of $rur$ starting at $r(j)$ count
inversions of $u$ ending at $j$, numbering $d_j+j-u(j)$. Modulo two the
change in parity is the sum of $r(j)$ and $r(u(j))$, which accounts for
the two signs in `glTwist_entry`.

## Refinement and the outer action

Take $A$ on an outer block shape $B$, subject to the numerical matching
condition `A.Matches σ`. The first parabolic and Levi are contained in
the outer ones. The representative of $w_1$ lies in $M$ and normalizes
$M_1$. That of $w_2$ sends $M_2$ onto $M_1$ by conjugation.

For $a=\operatorname{Ad}(t(w))\circ\theta$ and
$a'=\operatorname{Ad}(t(w'))\circ\theta$, the remaining assertions are

$$
a(M)=M,\qquad a(M_1)=M_1,\qquad
a(N_{P_1})\cap M=N_{P_1}\cap M,\qquad a'(M_2)=M_2.
$$

The intersection keeps only the root entries within each outer block,
where the refined action preserves the order of the twisted inner blocks.
All these equalities concern subgroups of the ambient matrix group.
`RefinedQuotientStatement` treats the integration quotients separately.
