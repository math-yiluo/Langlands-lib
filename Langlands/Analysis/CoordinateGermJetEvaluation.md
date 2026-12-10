# Open-set equations for coordinate differential operators

Let \(U\) be an open set in a finite real coordinate space and let \(f\)
be a smooth complex-valued function on \(U\). For each complex polynomial
symbol \(P\), the differential germs \(P(\partial)[f]_x\) for \(x\in U\)
have a common smooth representative on \(U\). The proof constructs it by
polynomial induction. Constant symbols multiply \(f\) by a constant,
addition adds representatives, and multiplication by a variable takes
the corresponding directional derivative.

`coordinateGermDifferential_eq_zero_of_eval_eq_zero` evaluates that
representative at every point of \(U\). If its values are all zero, the
representative agrees with zero in a neighborhood of each point of \(U\),
so the differential germs vanish.

`coordinateGermAnnihilator` consists of the symbols that annihilate a given
smooth germ. It is an ideal because the operator of a sum is the sum of
the operators and the operator of a product is their composition.
`span_le_coordinateGermAnnihilator_of_eval_eq_zero` applies the open-set
vanishing theorem to a set of generators and includes their ideal in the
annihilator at each point of \(U\).
