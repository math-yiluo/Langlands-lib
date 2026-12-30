# Hilbert-valued profiles from open-set interpolation

For a scalar function space \(W\subseteq\mathbb C^V\) and a complex Hilbert space \(H\), `HasHilbertProfiles W u` means that for a finite basis \(b_j\) of \(W\) there are fixed vectors \(z_j\in H\) with
\[
 u(x)=\sum_j b_j(x)z_j.
\]
The results also work in an incomplete inner product space.

## From joint square integrability to all slices

Let \(V\) be a finite-dimensional real normed space, \(U\) a nonempty open subset, and \(\mu\) a measure positive on nonempty open sets. Take s-finite \(\mu,\nu\). Suppose each \(x\mapsto f(x,y)\) belongs to a common `polyExpSpace` of finitely many linear exponents and bounded polynomial degree. Assume \(f\) belongs to \(L^2((\mu|_U)\times\nu)\).

`exists_hilbertProfiles_of_memLp` produces a continuous function \(u:V\to L^2(\nu)\) with `HasHilbertProfiles` for that same space. For every \(x\in V\), \(u(x)\) represents \(f(x,\cdot)\) almost everywhere for \(\nu\). This includes the boundary and the exterior of \(U\). The exceptional set in the second variable can depend on \(x\).

Fubini supplies square-integrable slices for almost every height in \(U\). Evaluations at all good heights separate the scalar space. Indeed, any member vanishing there is continuous and zero almost everywhere in \(U\), so it vanishes on \(U\) and hence everywhere by polynomial exponential uniqueness. `exists_hilbertProfiles_of_separating` expresses each dual basis coordinate as a finite linear combination of evaluations at good heights. Each coefficient is therefore square integrable. The basis reconstruction formula gives the claimed representatives, and continuity follows from the finite sum.

## Rank and norm estimates

`rank_bound` bounds the dimension of the span of \(u(V)\) by \(\dim W\), since all its elements lie in the span of the \(z_j\). `inner_mem` places \(x\mapsto\langle v,u(x)\rangle\) in \(W\) for each \(v\). Consequently `norm_le` transfers a scalar estimate from any sampling set to the Hilbert norm with the same constant. The proof pairs with \(u(x)\) at the target point, applies Cauchy–Schwarz on the sampling set and cancels \(\|u(x)\|\) when nonzero.
