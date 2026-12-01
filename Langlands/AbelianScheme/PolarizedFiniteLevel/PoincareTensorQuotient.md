# The Poincaré tensor on the square-zero quotient and the filtered tensor statement

Let \(R\) be an Artinian local \(\mathbb Q\)-algebra and \(I\) an ideal with
\(I^2=0\) and \(R/I\) local. For an abelian scheme \(A\) with finite cover
\(U\), the quotient tensor (`ArtinianPoincareTensorFamily.onQuotient`) is the
extension of the Poincaré tensor \(t\) along the quotient identifications
`deRhamH1QuotientEquiv`. Assume the reduction of \(A\) modulo \(I\) is polarized.

- `poincareTensorOf_quotientPerfect`: the family satisfies `QuotientPerfect`. This
  is `extendPairingTensor_bijective` applied to `poincareTensorOf_perfect`. The
  ranks agree through `deRhamPullbackIsoOfIsogeny`.
- `poincareTensorOf_quotientHodgeCompatible`: the family satisfies
  `QuotientHodgeCompatible`.
  - Every functional on the quotient module is the extension of a functional
    \(\varphi\) on \(H^1(A,U)\) (`exists_extendFunctional_eq`). Its contraction
    with the quotient tensor is the reduction of \(C_t\varphi\)
    (`tensorContraction_extendPairingTensor`, `deRhamH1QuotientEquiv_one_tmul`).
  - The extended functional vanishes on the quotient Hodge step exactly when
    \(\varphi\) takes values in \(I\) on closed-form classes. The quotient Hodge
    step is spanned by reductions of closed-form classes
    (`quotientPullClosedForms_surjective`, `scalarPullbackH1_closedFormClass`).
  - Suppose the reduction of \(C_t\varphi\) lies in the quotient Hodge step. Then
    \(C_t\varphi=\iota_Bg+w\) with \(w\in I\cdot H^1\)
    (`exists_closedFormClass_sub_mem_of_scalarPullbackH1`). The function block
    gives \(\iota_Bg=C_t(\psi\circ\pi)\), so \(\varphi-\psi\circ\pi\in I\cdot M^\vee\),
    and \(\varphi\) takes values in \(I\) on closed-form classes.
  - Conversely, if \(\varphi\) takes values in \(I\) on closed-form classes, split
    \(\varphi=\varphi_1+\varphi_2\) with \(\varphi_2\in I\cdot M^\vee\) and
    \(\varphi_1\) vanishing on closed-form classes. Then \(C_t\varphi_1\) is a
    closed-form class (`tensorContraction_mem_range_iff`), and \(C_t\varphi_2\)
    reduces to zero.
- `artinianPoincareTensor`: the statement `ArtinianPoincareTensorStatement` holds.
  The witnesses are the actual duals `artinianPoincareDual` with the tensors
  `poincareTensorOf`. The seven properties are:
  - `poincareTensorOf_perfect`;
  - `poincareTensorOf_hodgeCompatible`;
  - `poincareTensorOf_quotientPerfect`;
  - `poincareTensorOf_quotientHodgeCompatible`;
  - `poincareTensorOf_polarizationSwap`;
  - `poincareTensorOf_dualEndomorphismCompatible`;
  - `poincareTensorOf_markingCompatible`.
