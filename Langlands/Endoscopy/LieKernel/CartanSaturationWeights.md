# Weight automorphisms and the transverse weight sum

These algebraic lemmas supply the automorphism and the determinant exponent for dilation at a nilpotent element. The field has characteristic zero. Write $H=\operatorname{ad}h$.

Assume the eigenspaces of $H$ with integral eigenvalues span $L$. They form an internal direct sum because distinct integers remain distinct in the field. For $a\ne 0$, `weight_automorphism` multiplies the weight $j$ summand by $a^j$. The construction with $a^{-1}$ gives the inverse. The derivation identity sends the bracket of weights $i,j$ to weight $i+j$, so the action respects brackets on homogeneous elements and hence on all of $L$ by bilinearity. Central elements have weight zero and are fixed pointwise. For an $\mathfrak{sl}_2$ triple, `triple_weight_span` obtains the spanning hypothesis by applying `LieTrace.IntegralSl2WeightsStatement` to the three adjoint operators and checking their commutators.

For `transverse_weight_sum`, assume the Killing form is nondegenerate, $[h,e]=2e$, and a complement $W$ to $R=\operatorname{im}(\operatorname{ad}e)$ has a basis of weights $-m_i$ with $m_i\ge 0$. Then
$$
\sum_i m_i=\dim R.
$$
Indeed, the commutator relation makes $R$ invariant under $H$. Both $H$ and $\operatorname{ad}e$ are skew for the Killing form. The trace identities for a nondegenerate bilinear form and for the range of a raising operator give $2\operatorname{tr}H=0$ and $2\operatorname{tr}(H|_R)=2\dim R$. In the decomposition $R\oplus W$, the other diagonal block has trace $-\sum_i m_i$. Trace additivity gives the equality in the field, and injectivity of the natural number cast gives it in $\mathbb N$.
