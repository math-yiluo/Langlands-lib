# Trace weights for a CM action

For a CM field $M$ with complex conjugation $c$, the form
$$B(x,y)=\operatorname{Tr}_{M/\mathbf Q}(x c(y))$$
is symmetric by invariance of trace under $c$. The trace formula over the complex embeddings expresses $B(x,x)$ as a sum of squared absolute values, strictly positive for nonzero $x$.

`CMTraceBasis` is a rational basis $(e_i)$ orthogonal for this form. It exists by orthogonalization. The weights $w_i=1/B(e_i,e_i)$ are positive. For every rational bilinear map $f$ into a rational vector space, `average` gives
$$\sum_i w_i f(ae_i,e_i)=\sum_i w_i f(e_i,c(a)e_i).$$
Indeed the $j$-th coordinate of $ae_i$ is $w_j B(ae_i,e_j)$. Symmetry and the adjoint identity turn the last factor into $B(c(a)e_j,e_i)$. Expanding both sides and exchanging the two finite sums proves the identity.

This is the orthogonal basis calculation for the inverse trace form. It allows averaging pullbacks along a CM action while retaining positive coefficients.
