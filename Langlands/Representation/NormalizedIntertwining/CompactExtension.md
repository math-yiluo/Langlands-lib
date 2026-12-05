# Changing the parameter on the compact picture

`extendParameter` sends a section \(f \in I(\pi,s)\) to a section in \(I(\pi,t)\) with the same restriction to \(K=\mathrm{GL}_N(\mathcal O_F)\). It works for smooth inducing blocks and arbitrary complex parameters \(s,t\).

For \(g=p k\), with \(p\) in the standard block parabolic \(P_B\) and \(k\in K\), the formula is

\[
  \bigl(\operatorname{extendParameter}(f,t)\bigr)(g)
  = \left(\prod_i |\det p_i|^{t_i-s_i}\right) f(g).
\]

`exists_parabolic_mul_maximalCompact` obtains \(g=p k\) from `divisionMatrixIwasawa` by using the upper triangular factor as an element of \(P_B\). For \(p\in P_B\cap K\), the diagonal blocks of \(p\) and of \(p^{-1}\) are integral. The determinant norms of each pair of inverse blocks are at most one and their product is one, so the character \(\prod_i |\det p_i|^{t_i-s_i}\) is trivial on \(P_B\cap K\). This proves independence of the Iwasawa factorization and makes the multiplier identically one on \(K\).

`inducingAction_eq` identifies the change in the inducing action with this character. The multiplier has the corresponding left transformation property and is invariant under right \(K\)-translation. Intersecting a right stabilizer of \(f\) with the open subgroup \(K\) gives the open subgroup used in `Induction.smoothFunctionOf`. The lemma `compactRestriction_extendParameter` then follows by evaluating the multiplier on \(K\).

The construction is derived from the Iwasawa decomposition and the covariance of normalized induction in `Langlands.Representation.NormalizedIntertwining.Basic`. It supplies the common restriction to \(K\) used when comparing a rational family at different parameters.
