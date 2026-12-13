# Descent of simultaneous intertwiners

Let $A$ be a finite-dimensional algebra over an infinite field $k$, and let $L/k$ be a field extension. For families $x_i,y_i$ in $A$, `simultaneousIntertwiners` consists of the $u$ satisfying $u x_i = y_i u$ for all $i$. The index set can be infinite. `exists_simultaneous_intertwiner` proves that if the extended families are conjugate by a unit of $L\otimes_k A$, a unit of $A$ already intertwines them.

The proof uses the tensor coordinate argument of `MaximalEtaleConjugacyDescent` with a different criterion for invertibility. Write the given unit as a finite sum $\sum b_j\otimes v_j$ in a basis of $L/k$. Taking coordinates shows that every $v_j$ is in the intertwiner space. To replace the coefficients one at a time, suppose $u=X+cY$ is a unit. For $a\in k$ with $c-a\ne0$ we have

$$ X+aY=u(c-a)\big((c-a)^{-1}-u^{-1}Y\big). $$

Thus we can choose $a$ by avoiding zero and the spectrum of $u^{-1}Y$ with $(c-a)^{-1}$. The excluded set is finite by `finite_spectrum_of_finiteDimensional`, and the parameter map is injective. This proves `exists_subfield_unit_on_line`. Inducting over the finite support leaves a unit $1\otimes u_0$ with $u_0$ in the intertwiner space. Left multiplication by $u_0$ is injective, hence bijective by finite dimensionality, proving the claim.

The family formulation allows the conjugacy relation and relations on centralizer elements to descend together when comparing geometric and matrix descriptions of stable fibres.
