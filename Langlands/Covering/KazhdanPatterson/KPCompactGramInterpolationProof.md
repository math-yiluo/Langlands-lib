# Exact interpolation by finite compact weights

`kpCompactGramInterpolation` proves `KPCompactGramInterpolationStatement` by reproducing finitely many scalar matrix coefficients at the identity of the compact group.

For a finite family of continuous complex functions $F_i$ on $K$, consider the linear map
$$
 w\longmapsto \left(\int_K w(k)F_i(k)\,dm(k)\right)_i
$$
on the subspace of finite left-translation weights. `Arch.mem_closure_kernelAverage` and `dense_finiteWeights_of_compactGroup` place $(F_i(1))_i$ in the closure of its image. Here the auxiliary variable of the kernel average ranges over a singleton. The image is a subspace of a finite-dimensional space and hence closed. The lemma `reproduce` obtains a single weight attaining those values. Forgetting continuity maps its left orbit span onto a space containing all translates of the underlying function.

For each square-integrable function $f$, pullback along $r_k$ defines a continuous map $u_f$ into $L^2$ by `Continuous.compMeasurePreservingLp`. Since $m$ has mass one and each $r_k$ preserves $\mu$, the map $(k,x)\mapsto r_k x$ carries the product measure to $\mu$. Thus $w(k)f(r_k x)$ is jointly almost everywhere strongly measurable. The lemma `coeFn_integral_l2_ae_eq` shows that the Hilbert space integral of $w(k)u_f(k)$ is represented by the pointwise average in the statement.

Apply `reproduce` to $\langle u_{g_i}(1),u_{f_i}(k)\rangle$ to choose the first weight. With $A_i$ the resulting first averages, apply it again to $\langle A_i,u_{g_i}(k)\rangle$ to choose the second. Pull the inner products through the Bochner integrals and use conjugate symmetry. The $L^2$ inner product formula and the representative identities give the asserted equalities of integrals.
