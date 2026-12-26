# The geometric trace at a torus

The proper terms in the geometric expansions of Arthur, *A stable trace
formula I*, §§7 and 10, disappear for a torus. This gives a base case for
the Levi traces in *A stable trace formula III*, Corollary 3.3. The
argument uses a component of the given global group that is a torus over
the ground field. It works for nonsplit tori as well.

## The two induction orders

Commutativity makes the functor of the derived group trivial. Since the
derived inclusion is a monomorphism, all points of its source on any
test scheme agree. In particular the kernel of reduction of dual-number
points has dimension zero. `OrbitalLevis.isEmpty_of_torus` now follows
from strict decrease of this dimension for each proper Levi.

The torus is smooth, connected and solvable. It is a Borel of itself
because a closed subgroup through which the identity factors has an
inverse to its inclusion. The same argument works after extension to
the algebraic closure. This proves quasi-splitness and excludes the
equal-dimension alternative in the induction order for proper auxiliary
groups. The strict alternative is already impossible. Consequently,
`CoefficientCase.noProper_of_torus` gives an empty set of proper
representatives.

## Forms and traces

The coefficient sums over proper fibres and the geometric trace sum
over proper representatives are zero. Subtracting them leaves the
invariant form and invariant trace, respectively. The support conditions
on the smaller groups are vacuous. Given local finiteness of the
invariant blocks in the orbital range, `CoefficientCase.torusTrace`
builds a geometric trace with invariant map the orbital form, using
linearity from `geometricExpansion`.

For an independently given `TraceExpansion`, the invariant expansion
with its local splitting conditions is equivalent to equality of the
invariant map with this one. Indeed, the proper sum is empty and there
are no proper splitting conditions. This equivalence specifies exactly
the identification needed when using a given trace.

With that invariant input the residual trace agrees with the residual
form on every test. If the stably null test space is zero, every extended
basis index is stable. `hatStable_of_torus` expands the residual form
over this full set and uses `basisTrace_apply` on the image of the
cuspidal tests. In particular, for stable values $\phi$ with such a
representative it gives
$$
  \widehat S(\phi)=\sum_{\delta\in\Delta} b(\delta)\phi(\delta).
$$
This last assertion retains the zero-kernel and representative
hypotheses. It requires no separate stable expansion of the trace.
