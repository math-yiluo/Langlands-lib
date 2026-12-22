# The quadratic datum over two splitting fields

Let \(E/F\) be quadratic. Let \(W\) act on two extensions \(L,K\) of \(F\)
through continuous homomorphisms \(q,\rho\) to their Galois groups. Suppose
\(i:L\to K\) is an equivariant \(F\)-embedding. For embeddings
\(\tau:E\to L\) and \(\upsilon:E\to K\), the two tests
\[
q(w)\tau=\tau,\qquad \rho(w)\upsilon=\upsilon
\]
are equivalent. The proof first takes \(\upsilon=i\tau\), using injectivity
of \(i\) for the reverse implication (`weilStabilizer_comp`). Independence
of the embedding of a quadratic extension gives `mem_weilStabilizer_tower`.

For a topological group \(W\), Galois extensions \(L,K\) and dense images
of both actions, `quadraticDatum_tower` gives equality of the entire
endoscopic data, including the subgroups in \(\mathrm{GL}_3(\mathbb C)\times W\).
Indeed `quadraticDatum` uses just the fixing subgroup of \(W\) and its
index-two property. The comparison applies in particular to finite Galois
splitting fields. The two actions and their compatibility are inputs.

Now take \(F\) of characteristic zero, \(K\) a separable closure and \(L/F\)
Galois. Only \(q\) needs dense image for `quadraticTowerLHomeo`.
Writing \(T=E^1\), the source is \(\widehat T\rtimes_\rho W\), with the
dual torus formed from the cocharacter lattice over \(K\). The target is
the group in `quadraticDatum` formed over \(L\). The comparison of fixing
subgroups gives `dualEmbedding_action_tower` and allows `kalethaLHomeo` to
use the subgroup defined by \(q,\tau\). The resulting topological group
isomorphism sends \((z,w)\) to \((j_\upsilon(z)n(w),w)\), where \(n(w)\)
is the identity if \(q(w)\tau=\tau\) and `kalethaSwap` otherwise. It sends
the quadratic fixed point at \(w=1\) to \((s,1)\).

This is a compatibility result for the matrix construction in
`SL2QuadraticDatum` and `SL2TopologicalDual`, based on T. Kaletha,
*Lectures on the Stable Trace Formula with Emphasis on SL₂*,
Examples 3.14 and 3.37.
