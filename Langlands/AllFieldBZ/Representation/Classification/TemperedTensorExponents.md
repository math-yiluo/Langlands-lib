# Restricting central exponents of finite external tensor products

`norm_le_one_of_external_exponent` is the tensor step in the weak Jacquet
bounds for normalized products. Let $\pi_i$ be admissible complex
representations of topologized groups $H_i$ in a finite family. Let
$\phi_i:A_i\to H_i$ be continuous central homomorphisms from commutative
groups with separately continuous multiplication. Write $\Phi$ for their
product. Restrict the external tensor product first along $\Phi$ and
then along a monoid homomorphism $\beta:B\to\prod_i A_i$. If $\chi$ is
a generalized eigencharacter of the restriction, then $|\chi(b)|\le 1$
whenever each open-kernel generalized eigencharacter of $\pi_i\circ\phi_i$
has absolute value at most one at $\beta(b)_i$.

The proof uses `exists_eigencharacter_extension` for the admissible external
tensor product to write $\chi=\psi\circ\beta$, with $\psi$ an open-kernel
generalized eigencharacter of the product central action. Choose a nonzero
generalized eigenvector and an open subgroup fixing it. Its space of fixed
vectors is finite dimensional and stable under $\Phi$ by centrality.
`exists_eigenvector_of_mem_characterSpace` gives a nonzero simultaneous
eigenvector $z$ with character $\psi$.

For slot $j$, let $\psi_j$ be the restriction along the coordinate inclusion.
`slot_eigencharacter` replaces each action in that slot by the operator
$\psi_j(a)^{-1}\pi_j(\phi_j(a))$, whose action on the tensor fixes $z$.
If the operators had no nonzero common fixed vector in the factor, the
zero map would fix every such fixed vector. Then
`FiniteTensor.map_slot_eq_of_forall_fixed` would imply that putting the
zero map in slot $j$ fixes $z$, contradicting multilinearity and $z\ne0$.
A common fixed vector therefore gives $\psi_j$ as an eigencharacter of the
factor. Its kernel is open by continuity of the coordinate inclusion.
Multiplying the bounds for all slots proves the inequality, since every
tuple is the product of its single-coordinate inclusions.
