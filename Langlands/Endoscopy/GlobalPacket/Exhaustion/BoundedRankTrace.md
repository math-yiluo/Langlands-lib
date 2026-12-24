# Continuity of the selected trace under uniform rank bounds

Arthur, *The Endoscopic Classification of Representations*, §1.5,
pp. 45–46, equations (1.5.3)–(1.5.5) and Theorem 1.5.2, and Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary Groups*,
arXiv:1206.0882v5, §2.5, pp. 34–35, equations (2.5.1)–(2.5.8) and Theorem
2.5.2, describe discrete multiplicities using packet characters. The estimates
here give a sufficient condition for passing from separated tests to limits in
a trace identity for such a selection. They are analytic consequences of
finite-dimensional compression and the isometric action on the automorphic
Hilbert space.

If the range of a bounded operator $T$ lies in a finite-dimensional subspace
$U$, factor $T$ through the inclusion of $U$ and use cyclicity of the trace.
The resulting endomorphism of $U$ has diagonal entries bounded by $\|T\|$ in
an orthonormal basis. Thus `trace_bound_of_image` gives
$|\operatorname{tr} T|\leq (\dim U)\|T\|$. For a continuous linear family
with common $U$, `traceOnImage` uses the trace-class addition and scalar
multiplication laws and this bound to construct a continuous linear form.

For `HeckeDiscrete.operator`, orthogonal compression and the integrated
isometric action give `Selected.norm_operator`, an operator norm bound by
the scalar adelic $L^1$ norm of the test. `Selected.RankBound` imposes two
conditions on a linear test family parametrized by a seminormed space. The
$L^1$ norm is at most $C$ times the parameter norm, and each selected operator
has image in some subspace of dimension at most $n$. The subspace may depend
on the parameter. Given a linear form satisfying `HeckeDiscrete.IsTrace`,
`Selected.RankBound.trace` makes its restriction continuous with bound $nC$.
The module does not assert uniform rank bounds for arbitrary adelic tests.
