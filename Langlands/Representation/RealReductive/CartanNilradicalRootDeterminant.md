# Cartan factors of the nilradical determinant

These lemmas give the root calculation in the reduction of orbital integrals in Wallach, *Real Reductive Groups I* (1988), §7.4, pp. 249–250. Let the split component of a parabolic pair be the split part of the θ-stable Cartan, and let the positive system be adapted to the regular element $H_0$ of the pair. Write $S$ for the positive nonimaginary roots.

`complexNilradical_eq_iSup_cartanRootSpace` identifies the complexified nilradical with the sum of the Cartan root spaces indexed by $S$. To prove this, decompose the ambient complex Lie algebra into Cartan weight spaces, including weight zero. At each eigenvalue of $\operatorname{ad} H_0$, the weight spaces with that value span the eigenspace, since all other eigenspaces have sum disjoint from it. The real nilradical is spanned by the positive eigenspaces. After scalar extension only roots in $S$ can occur there, since imaginary roots vanish in real part and the negatives of roots in $S$ have negative real part. Conversely every vector of one of these root spaces belongs to the complex nilradical by positivity.

`det_nilradicalLeviAd_sub_smul_id` embeds the base change of the real nilradical into the complex Lie algebra, with image the subspace just computed. Transporting a basis assembled from the independent one-dimensional root spaces gives a diagonal matrix for $\operatorname{Ad}(h)-rI$ with entries $\xi_\alpha(h)-r$ for $\alpha\in S$. The determinant commutes with scalar extension. Taking norms for $r=1$ and $r=0$, factoring $\xi_\alpha(h)-1$, and using `nilradicalDet_sq` gives `nilradicalLangJacobian_inv_eq_prod`, namely
$$
J(h^{-1})=e^{2\rho(H(h))}\prod_{\alpha\in S}|1-\xi_\alpha(h)^{-1}|.
$$
Here $H(h)$ is the split coordinate of the Levi representative of $h$.
