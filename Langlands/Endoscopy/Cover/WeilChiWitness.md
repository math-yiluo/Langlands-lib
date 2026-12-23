# The χ-data comparison with a specified Weil matrix

`ChiComparisonLaw.restricted_witness` is a consequence of the comparison
in `Cover.ChiDataComparison` and the stabilizer calculation in
`Cover.WeilChiRestriction`. It takes `ChiComparisonLaw` as a hypothesis.
In its application to Kaletha's construction, the equality of root sets is
the first component of `RootChiFormulas`. The character data must satisfy
both the algebraic and the continuity requirements on the root fields.

Let $\psi_\alpha$ agree with $\chi_\alpha\circ\mathrm{Art}_\alpha$ on
$W_{+\alpha}$ for all roots. There is one genuine character $\theta$ attached
to the field characters $\chi$. For every prescribed matrix function $c$,
the classical embedding condition for $\psi$ is equivalent to the existence
of representatives and a twist by $\theta$ with Weil matrix $c$.

Choose $\theta$ from the comparison law before specifying $c$. Transport the
classical condition to the reciprocity functions using
`IsChiEmbedding.congr_on_stabilizers` and apply the converse clause of the law.
In the reverse direction the law supplies a classical matrix $c'$ for the given
twist. Evaluating both matrix formulas at the identity of the dual torus over
each $w$ and cancelling the common left factor gives $c'=c$. Transfer the
classical condition back along the same stabilizer equalities. This argument
uses neither a preferred transfer-factor value nor independence of choices.
