# Orbital values of two-place cuspidal traces

Arthur, *A stable trace formula III*, Corollary 3.3, pp. 41–42, evaluates
$\widehat I^M$ and $\widehat S^{\widetilde M'}$ on orbital images of tests.
The geometric trace forms act on tests. This module passes from these
linear forms to functions on the basis of distributions, retaining the
trace on the represented subspace under the geometric expansion hypotheses.

For a test subspace $S$, let $p$ take a test to its values under a family
of linear forms $\ell_x$. The construction `basisTrace` takes a linear
section of $p$ onto its range, applies the trace to that section and
extends the result linearly to all coordinate functions. There is no
assertion about the values of the extension off the range. If the trace
on $S$ is given by $\sum_x c_x\ell_x(g)$, `basisTrace_apply` evaluates
it at any represented $\varphi$ by using $p(i(\varphi))=\varphi$ for
the section $i$. The value $\sum_x c_x\varphi(x)$ on the range is thus
independent of the choices. The sums in Lean are `finsum`.

`TraceExpansion` carries a geometric trace, a family of test products,
the Levi expansion data, splitting spaces and orbital support. The
subspace used for `hatInvariant` and `hatStable` is the sum of the
corresponding two-place cuspidal spaces. The stable coordinates are
indexed by the stable basis $\Delta$. Under `GeometricExpansionStatement`
and `InvariantInput` or `StableInput`, the respective application lemmas
use the two simplifications of `CuspidalTrace` on the section. This
accounts for the two trace evaluations in the proof of Corollary 3.3.
The ordinary and stable expansion identities and splitting properties
are hypotheses. In the stable case the local and orbital comparisons,
coverage and restriction laws are also hypotheses. See `CuspidalTrace`
for their relation to *A stable trace formula I*, Proposition 2.2,
Lemma 7.2 and Theorem 10.1(b), and *The invariant trace formula II*,
Theorem 7.1(b).
