# Local conjugation into a Cartan

`regularCartanLift` proves `RegularCartanLiftStatement` for a real reductive group of inner type. The argument combines the splitting in `InnerTypeRegularCartanProof` with the local diffeomorphism theorem in `ExponentialConjugationSlice`.

At a regular element $g$ fixing the Cartan $\mathfrak h$ pointwise, the kernel of $\operatorname{Ad}(g)-1$ is exactly $\mathfrak h$. The image complements the kernel. Inverting $g$ leaves both subspaces unchanged, so the splitting applies to the convention used for the conjugation differential.

Project the smooth local inverse of the slice onto the two subspaces and include them in the Lie algebra. The resulting functions $X,Y$ vanish at $g$. Their values satisfy $Y(z)\in\mathfrak h$ everywhere, since the partial inverse takes values in the product of the two subspaces even outside its domain of smoothness. Commutativity in the Cartan implies that $g\exp Y(z)$ still fixes it pointwise. On the open target of the slice the inverse identity gives
$$
z=\exp X(z)\,(g\exp Y(z))\,\exp X(z)^{-1}.
$$
Here `boundarylessExponential_eq_exp` identifies the manifold exponential with the group's exponential.
