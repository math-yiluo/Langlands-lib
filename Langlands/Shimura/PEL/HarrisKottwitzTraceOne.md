# Integral correction of a self-adjoint unit

`CentralTraceOne O σ` records a central element $t$ in a subalgebra $O$ such that $t+\sigma(t)=1$ and $t-\sigma(t)$ has an inverse in $O$. These conditions express the trace and separability properties needed from the quadratic center in the lattice problem.

Suppose $O$ is finite over a compact Hausdorff Noetherian local ring, and $u$ is a self-adjoint unit with both $u$ and $u^{-1}$ in $O$. Then `CentralTraceOne.normalize` gives a unit $g$ with $g,g^{-1}\in O$ and $gu\sigma(g)=1$.

Indeed $d=t\sigma(t)$ is central and self-adjoint, and $4d-1=-(t-\sigma(t))^2$. Apply `symmetricOrder_norm` to obtain integral self-adjoint coefficients $x,y$ commuting with one another and with $u$. Put $g=x+ty$. Expanding the product gives $g\sigma(g)=x^2+xy+dy^2$, so $g$ has the integral two-sided inverse $u\sigma(g)$. The proof requires no division by two and no stability of the whole subalgebra under the involution.
