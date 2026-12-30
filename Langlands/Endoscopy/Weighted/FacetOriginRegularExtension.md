# Integral representatives of translated functions

Let $O$ be the integers in $K=F^{\mathrm{sep}}$ and $D$ a smooth
$O$-algebra. `integral_representative` assumes
`SeparableSectionDivisibilityStatement`. It uses the scalar denominator
argument in `IntegralModel.tensor_mem_range_of_integral_evaluations`
with that divisibility hypothesis in place of induction on a discrete
valuation.

Given $z\in K\otimes_O D$, `IsLocalizedModule.surj` gives $d\ne 0$ in
$O$ and $b\in D$ with $d z=1\otimes b$. If $z$ takes integral values
on all sections, evaluating the equality shows that $d$ divides every
value of $b$. The divisibility hypothesis gives $b=da$ in $D$. The
image of $d$ is a unit on the generic fibre, so $1\otimes a=z$.

`tame_realization_of_integral_translates` applies this argument to
each translated ambient function after undoing the action of the
Galois element on its values. The hypotheses supply regular functions
on the generic fibre representing these evaluations and a common
open subgroup of definition for the original ambient function and
its values, containing the fixing subgroup of the tame field. The
valuation is Galois invariant, so integrality is preserved. The
result gives a function with `HasTameRealization` and retains the
equality on the generic fibre for the identity translate. That
equality allows evaluation on dual numbers.
