# Detecting integral toral points on the Levi quotient

For a group acting on a $k$-algebra $A$ and an evaluation $f:A\to K$ in a
valued field, `InvariantIntegral` means that every fixed polynomial evaluates
in the valuation ring. This gives a criterion for checking the integrality
hypothesis in `UpperParameterJet` using functions on the quotient alone.

For a finite group, `InvariantIntegral.all` shows that every element of $A$
evaluates in the valuation ring. Indeed, write $B$ for the fixed subring.
Mathlib's `Algebra.IsInvariant.isIntegral` gives integrality of $A$ over $B$
by the monic orbit polynomial. By hypothesis $f$ restricts to a map
$B\to\mathcal O_K$, so $f(a)$ is integral over $\mathcal O_K$. The valuation
ring is integrally closed in $K$. This argument allows ramification and
requires no division by the group order.

For the toral algebra over a finite coefficient field, `toralValue_integral`
proves the reverse implication starting just with integral character values.
The nonzero constants have valuation zero by finite multiplicative order.
Induction on tensors and then on the symmetric algebra shows that every
polynomial has integral value. Applying the finite group result to the Levi
Weyl action and testing on the linear functions proves
`toralValue_integral_iff`.

If two evaluations agree on all invariants to any nonnegative valuation
depth, their invariant values differ by integral elements. Thus integrality
of the invariant values is equivalent for the two evaluations.
`RegularParameter.SameJet.integral_iff` applies the toral criterion to any
representatives witnessing equality of jets. In particular one integral
regular parameter suffices to certify the other at every natural depth.
