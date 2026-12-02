# Partial sums of a periodic sequence of torsion elements

`Langlands.partialSums f n` is the sum of the first \(n\) terms of a sequence
\(f\) in an additive commutative group. Its successive difference is \(f(n)\).
If \(f\) has period \(P\), splitting the sum into an initial block of length
\(P\) and the remaining terms shows that advancing by \(P\) adds the same
block sum at every index. Repeating this \(E\) times adds \(E\) times the block
sum. This vanishes when \(E\) kills every term, so the partial sums have period
\(EP\) (`Langlands.periodic_partialSums`).

`Langlands.exists_cyclicPrimitive` applies the result to a function on
\(\mathbf Z/P\mathbf Z\). If every value is killed by \(E\) and \(EP\ne 0\),
there is a function \(g\) on \(\mathbf Z/(EP)\mathbf Z\) with \(g(0)=0\)
and \(g(i+1)-g(i) = f(i\bmod P)\). The proof sums the pulled-back sequence
on natural-number representatives and uses the enlarged period to pass to
residue classes.
