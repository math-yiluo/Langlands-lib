# Descent and independence of transporters

`Langlands.GroupScheme.ActionStabilizer.stabilizerDescent` proves
`StabilizerDescentStatement`. It applies the descent of conjugation
between closed subgroups to the stabilizers appearing in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §2.1, pp. 29–30.

Naturality of the action and of points under base change shows that the
condition $gx_U=y_U$ persists on all refinements. For a point $t$ of the
ambient group on any refinement, `mem_range_fibreInclusion_iff` expresses
membership in the source stabilizer as $tx=x$. Conjugating that equation
shows that $gtg^{-1}$ lies in the target stabilizer exactly when $t$ lies
in the source. The action law also shows that $g^{-1}g'$ fixes $x$ if
$g'$ is a second transporter.

Separatedness of the action space makes both stabilizer inclusions
closed by `isClosedSubgroup_fibreInclusion`. For an fpqc cover $U\to T$
with transporter $g$, the two calculations give the conjugacy and
difference hypotheses of `fpqcConjugation`. Since the source stabilizer
is commutative, this yields a unique isomorphism satisfying the formula
on $U$. To compare it with conjugation by any transporter over
$V$, `canonicalTransport_of_fpqc` pulls back both formulas to
$V\times_T U$. They agree there by commutativity of the source stabilizer
and the difference formula. The projection to $V$ is fpqc, so injectivity
of evaluation gives the formula over $V$. Finally a canonical isomorphism
must satisfy the original formula on $U$, where the descent theorem
already gives uniqueness.
