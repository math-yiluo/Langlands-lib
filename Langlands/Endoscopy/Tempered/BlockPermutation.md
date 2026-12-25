# From fixedness of the product to normalized block maps

`Langlands.Endoscopy.Tempered.blockPermutation` proves `Langlands.Endoscopy.Tempered.BlockPermutationStatement` for a finite family of irreducible complex representations $\rho_j$ of groups $G_j$, with characters $\chi_j$ of subgroups $N_j$ whose functional spaces are lines spanned by the chosen $\ell_j\neq0$. This gives the algebraic part of the tensor argument of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Lemma 6.3.1 (pp. 106–107), for the general fixed classes of Appendix D.2 (pp. 181–182). The block maps $T_j$ go from $\rho_{\sigma j}$ to $\rho_j\circ\theta_j$, so they need not be endomorphisms of a single space. The proof uses only linear algebra of finite tensor products and the irreducibility hypotheses; no analytic input enters.

## Multiplicity one

For intertwiners $f,g$ into an irreducible representation and a nonzero functional $\mu$ on the target, $\mu f=\mu g$ implies $f=g$: a nonzero difference $f-g$ would be surjective, and then $\mu=0$. Applied to an endomorphism $f$ of $\rho_j$ and a scalar multiple of the identity, this gives Schur's lemma on each factor, since $\ell_j\circ f$ is again a $\chi_j$-functional and hence a multiple $c\,\ell_j$. With these scalar self-intertwiners, `Langlands.FiniteTensor.isIrreducible_external` proves that the external product $R$ is irreducible. Choose $x_j$ with $\ell_j(x_j)=1$. Then `Langlands.FiniteTensor.productFunctional_tprod` gives $\Omega(\bigotimes_j x_j)=1$, so $\Omega\neq0$ and $\bigotimes_j x_j\neq0$.

## Extracting and normalizing an intertwiner

Take any equivalence $A_0:R\simeq R\circ\eta$. For a slot $j$, split the output tensor into slot $j$ and its complement using `PiTensorProduct.equivPiTensorComplSingletonTensor` followed by the tensor swap. The image of $A_0(\bigotimes_k x_k)$ is nonzero, so `Langlands.FiniteTensor.eq_zero_of_contractRight` gives a functional $\mu$ on the complement with nonzero contraction. Varying only the input in slot $\sigma j$, applying $A_0$ and then contracting with $\mu$ gives a linear map $f:V_{\sigma j}\to V_j$, nonzero at $x_{\sigma j}$.

The coordinate hypothesis on $\eta$ carries the element of the product supported at $\sigma j$ with value $g$ to the element supported at $j$ with value $\theta_j(g)$. By `Langlands.FiniteTensor.external_mulSingle` and `Langlands.FiniteTensor.split_map_slot`, after splitting it acts on the retained factor only, and so commutes with contraction of the complement. Hence $f$ intertwines $\rho_{\sigma j}$ with $\rho_j\circ\theta_j$. The pullback $\rho_j\circ\theta_j$ is irreducible because $\theta_j$ is surjective (`Langlands.Induction.isIrreducible_comp_of_surjective`), so $f$ is bijective. By the hypothesis that $\theta_j$ carries $N_{\sigma j}$ into $N_j$ compatibly with the characters, $\ell_j\circ f$ is a $\chi_{\sigma j}$-functional, hence equals $c\,\ell_{\sigma j}$. The scalar $c$ is nonzero, since otherwise $\ell_j$ would vanish on the image of the surjection $f$. The rescaled equivalence $T_j=c^{-1}f$ satisfies $\ell_jT_j=\ell_{\sigma j}$.

## Tensor action, functionals and composition

Reindexing the tensor product by $\sigma^{-1}$ and then applying the tensor product of the $T_j$ gives a linear equivalence $A$ with $A(\bigotimes_j y_j)=\bigotimes_j T_j(y_{\sigma j})$. On pure tensors its equivariance $AR(g)=R(\eta g)A$ follows slot by slot from that of the $T_j$. The product formula for $\Omega$ and reindexing the finite product by $\sigma$ give
$$
\Omega\Big(A\bigotimes_j y_j\Big)=\prod_j\ell_j(T_jy_{\sigma j})=\prod_j\ell_{\sigma j}(y_{\sigma j})=\prod_j\ell_j(y_j),
$$
so $\Omega A=\Omega$. For an arbitrary functional $F$ on the tensor product transforming by $\chi_j$ under each $N_j$ embedded in slot $j$, fixing all inputs except the one in slot $j$ gives a $\chi_j$-functional, hence a multiple of $\ell_j$. Replacing the inputs one at a time by the $x_j$, by induction over finite sets of slots, gives
$$
F\Big(\bigotimes_j y_j\Big)=\Big(\prod_j\ell_j(y_j)\Big)\,F\Big(\bigotimes_j x_j\Big),
$$
and the product identity above then proves $FA=F$; the index set may be empty.

Uniqueness applies the first observation with $\mu=\Omega$ to two extensions for $\eta$ fixing $\Omega$, whose target $R\circ\eta$ is irreducible because $\eta$ is surjective. For composition, if $B$ is an extension for $\delta$ fixing $\Omega$, then $BA$ intertwines $R$ with $R\circ(\delta\circ\eta)$ and fixes $\Omega$, so by uniqueness every extension $C$ for $\delta\circ\eta$ fixing $\Omega$ equals $BA$.
