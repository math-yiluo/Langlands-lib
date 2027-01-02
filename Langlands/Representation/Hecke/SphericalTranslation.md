# A spectral obstruction for a regular Hecke translation

`Langlands.Hecke.SphericalTranslation.exists_weight_of_translation` is a finite-dimensional lemma derived from the wall relations in its hypotheses. The intended application uses a regular dominant translation $T$ by a sum of simple coroots with repetitions. For each simple coroot in that sum, $B_i$ translates by the difference between the regular vector and that coroot. The list product relation records this sum. All operators are normalized. The argument is algebraic and does not require a presentation theorem for a Hecke algebra.

Take the smallest subspace $U$ containing the distinguished nonzero vector $v$ and stable by $T$ and all $B_i$. Choose an eigenvalue $z$ of maximal modulus for $T$ on $U$. Its eigenspace for the dual action admits a common eigenvector for the commuting duals of the $B_i$, by `Langlands.EndomorphismBound.exists_common_eigenvector`. Extend this functional to $f$ on the ambient space, writing $b_i$ for the other eigenvalues. Minimality applied to the kernel inside $U$ gives $f(v)\ne 0$. Injectivity of $T$ makes its restriction invertible, so $z\ne 0$.

Fix an index and write $B=B_i$, $b=b_i$. The wall identity is

$$TST = B^2 S+c(B^2+BT),\qquad Sv=dv,\quad c\ge 0,\quad d>0.$$

Suppose $|z|<|b|$. The subspace $U\cap S^{-1}U$ contains $v$ and is stable by $T$ since $T^{-1}U=U$ and the right side of the identity maps the intersection into $U$. On the intersection the functional

$$g=(b-z) f\circ S + cb f$$

satisfies $z g\circ T=b^2 g$ by direct substitution. It is nonzero on $v$ since $(d+c)|b|>d|z|$. Therefore $b^2/z$ is an eigenvalue on the intersection, contradicting maximality. This proves $|b_i|\le |z|$ for each index.

Applying $f$ to the list identity on $v$ and taking norms gives $|z|^m\le |z|^m |z|$, where $m$ is the list length. Cancel to obtain $|z|\ge 1$. The eigenfunctional formula on $U$ then gives the asserted values on all positive powers and on the zeroth power.
