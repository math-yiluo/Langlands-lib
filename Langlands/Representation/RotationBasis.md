# A basis for cyclic descent

Let $K$ be a field, $R$ a commutative $K$-algebra, and $\zeta$ a primitive
$e$-th root of unity in $K$. Suppose the $R$-linear operator $\gamma$ on $N$
satisfies $\gamma d_j=\zeta^j d_j$ in a basis indexed by $0\leq j<e$.
Write $v_i$ for a finite eigenbasis of a $K$-linear operator $f$ on $V$,
with $f v_i=\zeta^{-w_i}v_i$ and $0\leq w_i<e$.

`CyclicEigenbasis.rotationBasis` is the $R$-basis
$d_{w_i}\otimes v_i$ of the fixed submodule of $\gamma\otimes f$ on
$N\otimes_K V$. The tensor basis has eigenvalues $\zeta^{j-w_i}$.
For a fixed tensor, each nonzero coordinate forces its eigenvalue to be one
by cancellation over $K$. Primitivity gives $j=w_i$. This proves spanning,
and independence follows by restricting the tensor basis to these pairs.

In the setting of `OrbitProjection`, take $f$ to be the action of the
distinguished group element on $V$. `OrbitProjection.invariantBasis` carries
this basis back through `fixedEquiv`. The lemma `project_invariantBasis`
identifies the projection of each resulting invariant tensor.

The construction models a branch of a normalized tame cover in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.8, p. 49. The powers
of the branch parameter give the vectors $d_j$ in that application.
