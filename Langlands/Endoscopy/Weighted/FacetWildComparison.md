# Comparing full fixer images using nearby tame positions

`nonTameImage_of_support` derives `NonTameImageStatement` from
`NonTameSupportStatement` and `OriginSurjectiveStatement` in each of the
two field universes. These are hypotheses of the theorem. The proof
combines the displacement and lattice arguments with the geometric
reduction at a position with tame root values.

Fix a transport \(t\) and a rational position \(v\) for it.
Assume `WaldspurgerGood N p` and `Module.finrank ℤ D.X ≤ N`, and suppose
every transport shift has denominator prime to \(p\). For any positive
grid denominator \(e\), `Wild.exists_nearby_respecting_supports` gives a
position \(w\) for \(t\) with tame root values and `Wild.Near R e v w`.
It satisfies `Wild.RespectsSupports R p v w`, meaning that for **every**
`Wild.Compatible p v J`, the changes \(w_a-v_a\) agree on the two
ends of each pair in \(J\). Here the toral shift is zero.

To see this, let \(J(a,b)\) relate input block \(a\) to
output block \(b\). For each input root choose one related output. If
the chosen output is toral, the input root value is tame by compatibility,
so every direction vanishing at tame roots vanishes there too. In this
case use the input root itself as the substitute. The resulting map on
roots preserves the space of restricted directions by the pullback
property of \(J\). Its action on this space is injective. Indeed, if the
substituted direction vanishes, the pullback vanishes on every root and
on the toral block. Each output has a related input by `Compatible.col`,
so the original direction vanishes as well.

Take the invariant direction given by `Wild.exists_invariant`.
`Wild.Invariant.compatible` applies invariance under this substitution
to conclude that the invariant direction takes equal values at the two
ends of **every** related pair. Moving to \(w\) by `Invariant.nearby`
therefore gives the required equality of changes.

Now take two framed local fields with the same finite residue field \(k\)
of characteristic \(p\), with tame gradings and charts normalized by
the same words and realizing \(t\). Take any chart coordinates. Even
when some root value at \(v\) has denominator divisible by \(p\),
`Realizes.common_grid` gives one grid for both charts, with denominator
prime to \(p\), containing the transport shifts. Choose \(w\) as above.
By the support hypothesis, a nonzero output leading term
requires a nonzero input on that same displacement level. This proves
`Preserves` for each full fixer element at \(v\), including its inverse.

The first element therefore fixes \(w\) by `fixes_nearby`. At \(w\) take
a single standard geometric grading for both charts. In each chart
`geometricPointReduction_of_origin` gives a reduction onto the same
fixed points using the assumed surjectivity. Lift the reduction of the
first element through the second reduction once. Equivariance and
injectivity of expansion give matching at \(w\) for every depth.
`fixes_original` puts that lift in the second full fixer at \(v\).
Finally `Wild.transfer` gives matching in the original coordinates at
all depths at \(v\).
