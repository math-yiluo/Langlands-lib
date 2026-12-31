# Domination for exponential twists of local height forms

For the regular limit used in the character comparison in Arthur,
*A stable trace formula I*, §6, pp. 88–89, this is a sufficient criterion
for bringing a limit inside a height integral. The additional hypothesis
`HeightLimit.Twists` requires the regular invariant form at each place
and fixed orbital class to be the limiting form multiplied by an
exponential of a linear functional of the parameter. The exceptional
null set of heights may depend on the class and place. The criterion
applies at a fixed tuple, for example the inducing tuple. It does not
assert such a twisting law for arbitrary weighted forms.

`Twists.weak` combines continuity at zero with the branch comparison on
the regular set. `Twists.tensor` adds the local exponents on pure tensors
and extends to their linear combinations. For a nonzero splitting
coefficient the regular integrands are integrable by the semi-global data.
Two arguments then give the majorant required by `Dominated`.

* `Twists.dominated_unitary` applies when the total exponent has zero
  real part almost everywhere for each regular parameter. The norm at
  any one regular parameter suffices.
* `Twists.dominated` uses the norm of the exponential times the norm of
  the limiting evaluation. This is a convex function of the parameter
  over the reals. If zero is interior to the convex hull of the regular
  parameters, `uniform_majorant` gives one integrable bound near zero.
  Indeed, the parameters admitting an integrable upper bound form a
  convex set. Insert a simplex around zero in that set and sum the norms
  of majorants for its vertices. Convexity gives the desired bound on
  the simplex. `hull_near_zero` verifies the interior condition for an
  open regular set whose closure is a neighborhood of zero.

Both arguments use only scalar estimates. They require no measurable
choice of the linear functionals defining the twists.
