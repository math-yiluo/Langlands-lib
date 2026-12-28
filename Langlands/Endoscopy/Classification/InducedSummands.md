# Residual summands in a second parabolic induction

This is an internal construction with the `Summands` and `ParabolicModel` of `LocalIntertwining`. It applies to a residual representation $\rho$ of $H$ split into finitely many representations $\tau_j$, with equivariant inclusions and projections. The same representation can occur several times. Given $\sigma$ on $L$ and a parabolic model $P$ for $G$ with Levi $L\times H$, `induceResidual` constructs the splitting

$$
I_P^G(\sigma\boxtimes\rho)
\simeq \bigoplus_j I_P^G(\sigma\boxtimes\tau_j).
$$

In a nested presentation $\sigma$ can be the entire product of the outer GL representations. Neither the input nor the output splitting requires inequivalence or irreducibility of the summands.

`tensorRight` tensors the identity of $\sigma$ with a residual intertwiner. `tensor` applies this to the inclusions and projections. On pure tensors the retraction and orthogonality equations reduce to the given equations on the second factor. Completeness follows by moving the finite sum into that factor. Tensor induction extends the equations to sums.

`onSections` inflates an intertwiner along the Levi projection, twists both sides by the same half character and applies smooth induction. It allows the source and target spaces to lie in distinct universes. Since the resulting map acts pointwise on values of sections, `parabolic` proves retraction and orthogonality by evaluation. Linearity of evaluation gives completeness. Combining the two splittings gives `induceResidual`.

If a residual endomorphism acts by a scalar on one inclusion, `induceResidual_scalar` proves that its induced map acts by that same scalar on the induced inclusion. The proof again starts on pure tensors and evaluates sections pointwise. Identifying this induced map with a prescribed normalized intertwiner in another presentation is a separate issue.
