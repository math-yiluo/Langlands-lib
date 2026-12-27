# An orbit kernel from an invariant Jacobian

Use the action, character and linear forms of `ReflectionAction` on $V=\mathbb C^n$. Write $\Delta$ for the product of the forms. Assume the action is faithful. Suppose $P_1,\ldots,P_n$ are invariant complex polynomial functions on $V$ and for some nonzero scalar $c$ they satisfy
$$
\det\big(dP_i(z)(e_j)\big)_{ij}=c\,\Delta(z)
$$
in the standard basis.

`OrbitKernelJacobianStatement` asserts the existence of a finite family of pairs of polynomials $p_j,q_j$ with $\sum_j p_j(z)q_j(z)=\Delta(z)$ and $\sum_j p_j(z)q_j(wz)=0$ for every nonidentity $w$. This algebraic implication does not require finiteness of the group.

This criterion supplies the orbit kernel for the invariant decomposition and extension in `PaleyWienerDecomposition` and `PaleyWienerExtension`. It is derived from the need to isolate the identity term in a sum over a Weyl group, motivated by the Raïs decomposition in Clozel–Delorme II, Lemma C.1, pp. 221–222, and the use of invariant extension in Delorme–Mezo, Lemma 9, pp. 367–368. The construction uses the determinant of a matrix of polynomial divided differences. The existence of invariant polynomials with this Jacobian is a separate hypothesis.
