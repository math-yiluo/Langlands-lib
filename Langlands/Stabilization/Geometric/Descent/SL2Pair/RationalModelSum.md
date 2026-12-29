# The outer rational sum at the quarter turn

Arthur, *A stable trace formula II. Global descent formulas*, §1
(1.4), (1.5), (1.8) and §2 (2.8), sums over rational semisimple
classes. The coefficient of the inner sum includes the reciprocal
of the order of the group of rational components. Here the central
extension is the identity on \(SL_2\times SL_2\) over \(\mathbb Q\)
and \(S\) contains `essentialPlaces ℚ`.

`rationalModelSum` takes an `InvariantTerm` at the explicit bounded
representative `quarterTurnBounded` and constructs an `InvariantSum`
on the whole rational localization fibre. It uses the split levels.
The quarter turn has indicator one. By `RotationFibre`, every class
of nonzero indicator equals the quarter-turn class. The fibre itself
need not be a singleton. The term supplies the bounded representative,
and integrality follows from the explicit quarter-turn section at
every place.

The general lemmas `InvariantSum.supported_at` and `value_at` use
invariance of the weights under conjugacy. For any choice of rational
representatives the weighted function has support contained in the
one distinguished class, and its sum is its value there. Consequently
the invariant and endoscopic sums here are the two inner values of
the supplied term.

`rationalModelSum_descent` assumes the two equalities of the ambient
elliptic coefficients with those inner values. It deduces the two
full sums, finite support for arbitrary representatives and the
single-coordinate formula (1.8). For the latter, the split product
is its own derived group and is simply connected, so the component
orbit in the rational sum reduces to one unipotent coordinate.
The identification of the ambient coefficients is a separate input
to this step.
