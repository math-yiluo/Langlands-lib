# The contragredient Weyl action in Cartan coordinates

`cartanAction` proves [CartanActionStatement](Cartan.md) for any field $k$,
root datum $P$, integral basis $B$ of the character lattice $X$ indexed by
$\mathrm{Fin}\,n$, and Weyl element $w$. Write $W$ for `Local.lieAction k P w`.

The two conductor formulas subtract the dimension of the same subspace.
Indeed `weightSpace W 1 0` is the kernel of $W-\mathrm{id}$ since $1^0=1$.
`LinearMap.fixedSubmodule_eq_ker` identifies this kernel with the fixed
submodule in `Local.generatorConductor`.

Let $\rho$ be `Local.characterAction P` viewed as a homomorphism to the
endomorphism monoid of $X$. Take the integral matrix
$$
M = [\rho(w^{-1})]_B^{\mathsf T}.
$$
With $d=\operatorname{orderOf}(w)$, raising the transpose to the $d$th
power gives the transpose of the matrix of $\rho((w^d)^{-1})$, hence the
identity. This uses only $w^d=1$ and requires no finiteness assumption on
the Weyl group.

To compute the matrix over $k$, let $e_i=1\otimes B_i$ and write $e^j$
for the dual basis vector. By `Local.lieAction_apply`, the entry in row
$i$ and column $j$ is
$$
(W e^j)(e_i) = e^j(1\otimes\rho(w^{-1}) B_i).
$$
`Basis.baseChange_repr_tmul` gives the image in $k$ of the $j$th integral
coordinate of $\rho(w^{-1}) B_i$, which is $M_{ij}$. Applying the same
action formula to $1\otimes\alpha_i$ and using `weylGroup_apply_root`
gives the evaluation of $v$ on the root indexed by the permutation of $i$
under $w^{-1}$.
