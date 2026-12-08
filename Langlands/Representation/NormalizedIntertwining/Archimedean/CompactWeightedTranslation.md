# Smooth weighted translates over a compact parameter space

Let \(j:K\to\mathrm{GL}_n(F)\) be a continuous map from a compact space with a finite Borel
measure \(\nu\). For a continuous weight \(c:K\to\mathbb C\), `compactWeightedTranslate`
sends \(f\) to \(a\mapsto\int_K c(q)f(j(q)a)\,d\nu(q)\).
The operation on a linear realization by continuous functions is `compactWeightedRealization`.

The right derivative commutes with each left translation by associativity. The integrands for
every iterated right derivative are jointly continuous in \(q\) and \(a\). Compactness gives a
bound uniform in \(q\) on a neighborhood of each \(a\), so differentiation under the integral
gives `compactWeightedTranslate_smooth`. These facts are used for compact averages in the
comparison of induced realizations.
