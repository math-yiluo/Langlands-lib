# Whittaker normalization for permuted inducing blocks

`Langlands.Endoscopy.Tempered.BlockPermutationStatement` isolates the algebraic step of passing from a fixed class of a product to maps between its factors. It applies to a finite family of complex irreducible representations $\rho_j$ of groups $G_j$. Each subgroup $N_j$ has a character $\chi_j$ with one-dimensional space of equivariant functionals on $\rho_j$, and $\ell_j$ is a chosen nonzero such functional. The external tensor product $R$ is irreducible and its product functional $\Omega$ is nonzero.

Suppose an automorphism $\eta$ of the product has coordinates
$$
(\eta g)_j=\theta_j(g_{\sigma j}),
\qquad \theta_j:G_{\sigma j}\simeq G_j
$$
for a permutation $\sigma$. Each $\theta_j$ sends $N_{\sigma j}$ into $N_j$ preserving the character. Suppose $R$ is equivalent to $R\circ\eta$. Then there is a unique extension $A$ in the forward convention $A R(g)=R(\eta g)A$ satisfying $\Omega A=\Omega$. It fixes every functional transforming by the specified character on each individual subgroup embedded in the product. There are equivalences $T_j:\rho_{\sigma j}\simeq\rho_j\circ\theta_j$ satisfying
$$
\ell_j T_j=\ell_{\sigma j},\qquad
A(\bigotimes_j x_j)=\bigotimes_j T_j x_{\sigma j}.
$$
If $B,C$ are any extensions for $\delta,\delta\circ\eta$ fixing $\Omega$, then $C=BA$ as operators.

## Origin and scope

This is a derived generalization of the tensor calculation in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.7 and 1.10 (pp. 24, 29–30), Lemma 6.3.1 (pp. 106–107) and Appendix D.2 (pp. 181–182). For the GL part of a tempered Levi the full inducing class may be fixed while a local twist carries one factor to a different factor. The hypotheses allow this by using only fixedness of the whole product. To recover the maps, one can contract an intertwiner in all output slots except one and use irreducibility, then normalize by multiplicity one. Lemma 6.3.1 treats a special case with a single GL block. The statement here makes no assertion about transfer of tests, the component pairing or identification of the resulting operator by an endoscopic character identity.
