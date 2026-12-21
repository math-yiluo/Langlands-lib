# The projection of a Laurent loop

`LoopProjectionStatement` is an internal compatibility for the integral
orbit condition of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§3.2, and the Frobenius action in §8.2. It allows the action on a loop to
be tested on the original integral model.

Let \(F\) be the fraction field of a domain \(R\), let \(E=K((t))\) be
the fraction field of a domain \(A\), and fix compatible towers
\(R\to A\to E\) and \(R\to F\to E\). Given a model \(N/R\) of a group
scheme \(G/F\), first extend it to \(A\) and then pull back by a morphism
\(b:\operatorname{Spec}K[[t]]\to\operatorname{Spec} A\) compatible with
the indicated generic point. Denote the resulting model by \(B\).

For \(g\in G(E)\), project the punctured disc point `rationalLoopEquiv B g`
through the two pullbacks to \(N\). This is the composite of the
\(E\)-coefficient point of \(G\), the inverse of the original generic
identification and the projection of the generic fibre to \(N\). For
any \(F\)-automorphism \(\tau\) of \(E\), the projected loop of
\(\tau(g)\) is therefore the projected loop of \(g\) precomposed by
\(\operatorname{Spec}(\tau)\). This last equality takes place on the
original model even if no action on the intermediate disc has been chosen.
