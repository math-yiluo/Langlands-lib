# Natural evaluation of relative one-forms in a dual-number direction

An algebra map \(g\colon A\to B[\epsilon]/(\epsilon^2)\) yields a base-linear
evaluation of relative one-forms on \(A\) in \(B\). The action of \(A\) on \(B\)
is through the constant coefficient of \(g\). The evaluation sends \(dx\) to
the \(\epsilon\)-coefficient of \(g(x)\), and it sends \(d\log v\) to the
\(\epsilon\)-coefficient of \(g(v)\) when the constant coefficient of \(g(v)\)
is one. These are the properties of `epsilonCotangent` with the scalar action
restricted to the base.

In a commutative square of such points, `epsilonEvaluation_natural` commutes
with the pullback of one-forms and change of coefficient algebra. The
coefficient comparison proves the equality on \(dx\). Additivity extends it
to sums, and the constant coefficient comparison proves compatibility with
scalars in \(A\). The universal differentials span the Kähler module over
\(A\), so these identities prove the comparison.
