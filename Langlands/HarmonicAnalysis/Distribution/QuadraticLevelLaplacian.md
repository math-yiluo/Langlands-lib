# The Laplacian on a quadratic level weight

For a real bilinear form $B$ and a continuous linear endomorphism $P$,
`projectedQuadraticLevel` is $q(x)=B(Px,x)$. This smooth function is useful for
localizing test functions near the cone $q=0$. When $B(Px,y)=B(Py,x)$,
its differential sends $v$ to $2B(Px,v)$.

Suppose further that $B$ is symmetric and nondegenerate and $P^2=P$.
For a real test $f$ on an open set and a smooth real function $\theta$,
`bilinFormLaplacianTestCLM_projectedQuadraticLevel` gives
$$
\Box_B(f\theta(q))=\theta(q)\Box_B f+4\theta'(q)df_x(Px)
 +(2\operatorname{tr}(P)\theta'(q)+4q\theta''(q))f.
$$
The proof differentiates the product in each pair of dual basis directions.
Dual reconstruction yields two equal first derivative contributions and
contracts the squared gradient to $4B(Px,Px)=4q(x)$. The trace of the
Hessian of $q$ is twice the trace of $P$.
