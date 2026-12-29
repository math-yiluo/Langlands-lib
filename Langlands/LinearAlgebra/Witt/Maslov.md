# The Kashiwara–Maslov class of a triple

Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.2, pp. 73–76, Definition A.2.2 and Proposition A.2.5(1–2), use a finite-dimensional symplectic space over a field $k$ of characteristic different from two. For a nondegenerate alternating form $\eta$, `Langlands.Witt.IsLagrangian η L` means $L^\perp=L$. In particular, `IsLagrangian.pair_eq_zero` gives vanishing of $\eta$ on pairs in $L$ by the definition of the orthogonal complement.

For submodules $L,M,N$ of $V$, `maslovForm η L M N` sends $(x,y,z)\in L\times M\times N$ to
\[
\eta(x,y)+\eta(y,z)+\eta(z,x).
\]
The Lean definition takes the diagonal of the sum of the three bilinear maps obtained from the indicated coordinate projections and submodule inclusions. There is no factor of $1/2$. The class `maslov η L M N` is `classOf` of this form, so it uses the radical quotient even for a triple with intersections. On Lagrangians this is the index of Definition A.2.2. The formula also makes sense for arbitrary bilinear forms and subspaces, which is useful when restricting to a subspace and mapping to a quotient.

`maslov_cyclic` uses the linear equivalence $(x,y,z)\mapsto(y,z,x)$, which permutes the summands in the formula. For alternating $\eta$, `maslov_swap` interchanges the last two entries and changes the ambient form to $-\eta$ by skew symmetry. `maslovForm_neg` identifies the resulting quadratic form with the negative of the original one. These are the form calculations for the generators of the permutation group. Conversion of the negative quadratic form to the additive inverse class is a separate Witt identity.

`maslov_map` applies the form-preserving linear map to each argument. The induced map to the product of the three images is surjective and pulls back the new form to the old one, so `classOf_comp` proves equality of classes. Symplectic invariance is the automorphism case.

The operation `Langlands.SymmetricBilinear.orthogonalSum` from `Langlands.LinearAlgebra.OppositeBinarySubforms` adds two pairings on the corresponding components of a product. The direct sum formula `maslov_prod` follows from Definition A.2.2 by regrouping the six coordinates. The resulting equivalence pulls back the orthogonal sum of the two cyclic forms to the cyclic form of the product submodules. The class equality then follows from `classOf_comp` and `classOf_prod`.
