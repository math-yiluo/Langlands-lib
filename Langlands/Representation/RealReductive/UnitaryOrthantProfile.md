# Scalar profiles of positive-orthant integrals

For a finite set \(I\) and a test \(f\) on the real line with values in a real
Banach space, `unitaryOrthantProfile` integrates
\(f(t+\sum_{i\in I}u_i)\) over the positive orthant with product Lebesgue measure.
Such profiles occur when each complex coordinate in a rectangular block is
replaced by its weighted squared radius.

Suppose \(f\) is smooth and vanishes on \([R,\infty)\). The profile is the
\(|I|\)-fold iterate of the upper primitive \(f\mapsto(t\mapsto\int_t^R f)\).
The proof reindexes by `Fin` and uses Fubini to split off one half-line.
On the orthant the integrand vanishes outside the box with coordinate bounds
\(0\) and \(\max(R-t,0)\), which gives integrability for the product formula.
Translation identifies each half-line integral with the upper primitive.
For the empty product, the measure is the point mass on the unique empty tuple.

Each upper primitive is smooth, vanishes on \([R,\infty)\), and has derivative
equal to minus its integrand by the fundamental theorem of calculus.
Consequently, the profile is smooth and its derivative of order \(|I|\) is
\((-1)^{|I|}f\).
