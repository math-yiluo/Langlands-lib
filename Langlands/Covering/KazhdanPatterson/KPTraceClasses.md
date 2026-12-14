# Grouping a summable trace comparison by representation classes

`kpTraceClasses` proves `KPTraceClassesStatement`. Given admissible representations indexed by a type and complex weights, one can group all summable weighted traces by equivalence class, using the same index set, representatives and new weights for every Haar measure and every test. Each retained class has a representative of nonzero original weight, and its original weights sum to its nonzero new weight. The representatives are pairwise inequivalent. If a finite list covers the equivalence classes of all terms of nonzero original weight, only finitely many classes remain.

## Derivation

Take the quotient by representation equivalence. `HasSum.tsum_fiberwise` groups a summable trace by the quotient map. `Character.distribution_eq_of_equiv` makes the trace constant on each fiber, so the fiber sum equals the trace of a representative times the `tsum` of the weights on the fiber.

This argument allows weights that are not summable on a fiber. In that case their `tsum` is zero, and `tsum_mul_right` still applies. Such a fiber contributes zero for every test for which the original weighted trace is summable. Restricting to the support of the new weights therefore preserves every asserted sum. On this support a nonzero original weight exists and the fiber weights are summable. Finally, the support lies in the image of any finite list covering the original classes of nonzero weight.
