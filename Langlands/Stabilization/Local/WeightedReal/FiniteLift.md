# Lifting the weight on finite tests

`FiniteLiftStatement` is a trace step for Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. I, V.1.2, p. 471.
The face computation in `FaceDescentStatement` calls for a sum over compact
types for each relevant Levi. Here one obtains that sum for a finite-rank
test from a formula on each individual type. Left compact-finite tests
in `FiniteWeightedTraceStatement` motivate the two assumptions on the
unweighted operator.

Take a complex Hilbert space \(V\), a subspace \(F\) with a representation
of a group \(K\), and projections \(p_i\) forming an `IsBlockFamily` on
\(F\). In particular, the ranges \(H_i\) are finite dimensional, the
projections are mutually annihilating and each vector of \(F\) is a finite
sum of its components. Take bounded extensions \(\ell_i:V\to H_i\) of
those projections, a bounded finite-rank operator \(U\) on \(V\) with
image in \(F\), and bounded endomorphisms \(M_i\) of \(H_i\). Denote the
inclusions in \(V\) by \(e_i\). Then there is a trace-class operator \(T\)
on \(V\) with
\[
 \ell_i T=M_i\ell_i U,\qquad
 \sum_i \operatorname{tr}_{H_i}(M_i\ell_i U e_i)=\operatorname{tr}_V(T).
\]
The sum is unordered (`HasSum`).

Let \(X\) be compact and second countable with Borel probability \(\mu\),
\(E\) a separable complex Hilbert space, and \(j:V\to L^2(X,E)\),
\(r:L^2(X,E)\to V\) bounded with \(rj=1\). Let \(W:D\to E\) be linear
on a subspace of \(E\) with graph closed in \(E\times E\).
`ActsFibrewise` on \(H_i\) means that for each \(x\in H_i\), almost
everywhere \((je_ix)(k)\in D\) and \(W((je_ix)(k))=(je_i M_ix)(k)\).
If this holds on every type, then for each \(v\in V\), almost everywhere
\((jUv)(k)\in D\) and \(W((jUv)(k))=(jTv)(k)\).

If in addition \(jUr\) is represented by a continuous operator-valued
kernel \(A\), there is a trace-class operator \(L\) on \(E\) such that for
every \(x\) the vector \(\int_X A(k,k)x\,d\mu(k)\) lies in \(D\), its image
under \(W\) is \(Lx\), and the same block series sums to
\(\operatorname{tr}_E(L)\). The identification of an intertwining family
with the given type actions remains a hypothesis of this application.
