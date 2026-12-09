# Division in a multiplicatively closed Tate system

`indexProduct` takes two positive torsion levels in a
multiplicatively closed system to their product in the same system.
For a selected level \(n\), `integral_nsmul_injective` proves
injectivity of multiplication by \(n\) on the coherent Tate group.
`integral_exists_nsmul_of_evaluation_eq_zero` proves that a family
with zero \(n\)-coordinate is \(n\) times a family in the same group.
At each selected level \(i\), that divided family uses the
\(ni\)-coordinate of the original family viewed as \(i\)-torsion.

If actual group homomorphisms \(f\) and \(r\) have both composites
equal to multiplication by \(n\), `integral_exists_map_reverse_iff`
identifies the image of \(r\) by the condition that \(f\) kill the
\(n\)-coordinate. The condition makes \(f(x)\) divisible by \(n\).
Applying \(r\) to a quotient of \(f(x)\) by \(n\) recovers \(x\) by
injectivity of multiplication by \(n\).

These are the division and image arguments of `FullEvaluationKernel`
and `FullIsogenyImages` applied within a multiplicatively closed
tower. This allows the torsion subgroup construction used for PEL
lattice normalization in Lan, *Arithmetic compactifications of
PEL-type Shimura varieties* (2008), § 1.4.3, to use only levels
prime to the chosen prime.
