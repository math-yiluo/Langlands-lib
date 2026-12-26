# A trace-one element from tame geometric inertia

The lemma `Langlands.Ngo.Hitchin.TameInertia.trace_one` is an algebraic
ingredient for infinitesimal lifting in `TameInertiaNormStatement`. Let a finite
group \(G\) act on a commutative ring \(B\) by ring automorphisms. Assume that
an integer \(n\ge 0\) is a unit in \(B\) and that \(g^n=1\) whenever \(g\)
fixes a geometric point of \(\operatorname{Spec} B\). Then there exists
\(w\in B\) with \(\sum_{g\in G} g(w)=1\).

The proof uses the ideal of traces in the invariant ring \(A=B^G\). The
trace takes values in \(A\) by reindexing, and multiplication by an invariant
commutes with taking traces. If this ideal is proper, choose a maximal
ideal containing it. Since \(B\) is integral over \(A\), the maximal ideal
lifts to one in \(B\). Compose the residue map with the inclusion into an
algebraic closure to obtain a geometric point \(x:B\to\Omega\).

All sums \(\sum_g x(g(b))\) now vanish. Grouping identical maps in this sum
gives a linear relation among distinct multiplicative characters of the
monoid \(B\) with values in \(\Omega\). By linear independence each coefficient
is zero. The coefficient at \(x\) is the order of the stabilizer of \(x\).
In characteristic zero it is nonzero. In positive characteristic \(p\),
divisibility of this order by \(p\) would give an element of order \(p\)
in the stabilizer by Cauchy's theorem. This would force \(p\mid n\), contrary
to invertibility. Thus the trace ideal is the whole ring.
