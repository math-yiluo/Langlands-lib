# Basic cocycles at one splitting level

Fix a fundamental coordinate \((a,t)\) at a level \(N\), a finite Galois
splitting field \(L\) for the torus, and a cocharacter \(y\) over \(L\).
Write \(j\) for extension of cocharacters, \(P\) for projection from the
extension, \(p\) for restriction to \(L\), and \(M\) for the finite group
norm. The representative `KottwitzLevel.cocycle` has value
\[
  (j(My))(t(w))\, b_y(p(P(w))),
\]
where \(b_y\) is `KottwitzSplit.standard`. The multiplication law for
\(t\) and invariance of \(j(My)\) convert the cocycle identity to the
differential formula for \(b_y\). Each factor is locally constant and
the restriction to the kernel is \(x\mapsto j(My)(x_N)\).

For the converse, assume characteristic zero and work over a separable
closure. If a basic cocycle restricts to evaluation of \(m\) at this
level, conjugating kernel elements and using `dPoints_eval_ext` shows
that \(m\) is invariant. Divide the cocycle by evaluation of \(m\) on
the coordinate. The result is constant on fibers of the projection, and
a continuous section makes the resulting cochain locally constant.
Since the torus splits over \(L\), the cocharacter \(m\) comes from a
finite invariant cocharacter. `KottwitzSplit.section_surj` now proves
`KottwitzLevel.surj` by the reverse multiplication calculation.

`basic_restrict_eq` shows directly that a coboundary does not change the
restriction. Consequently, equality of classes forces equality of the
finite norms. Once these norms agree, the common coordinate terms cancel,
and the relation between the two cocycles says that the section cochain
of the difference is principal. `KottwitzSplit.principal_iff` gives both
directions of the resulting criterion `KottwitzLevel.eq_iff`.
