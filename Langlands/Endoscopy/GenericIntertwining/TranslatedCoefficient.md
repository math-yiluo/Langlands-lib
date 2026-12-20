# The local coefficient with left translation

AGIKMS (arXiv:2410.13504v3), §2.1, Lemma 2.1.4, gives the determinant
minus one identity with $L(\epsilon)$ on the source. The proof factors
$w$ as $(w\epsilon^{-1})\epsilon$ with the intermediate parabolic
$\epsilon P\epsilon^{-1}$. This module applies the integral comparison
of `Translation` to that factorization and checks the Jacquet functional
on the two presentations of the target.

For an equivalence of inducing representations constant as a linear map
along a parameter line, `Flat.map` preserves flat sections.
`JacquetCell.Continues.comap` pulls back both the inducing functional and
the continued Jacquet functional. Flat lifts pull back by the inverse
equivalence, which is also constant. Equality of integrands gives the
integral formula, and analyticity follows by applying the given continuation
to the image of a flat section.

`LiftProduct.continues` treats a product of representatives without central
discrepancy. The alignment is the identity on carrier elements. Thus the
inducing functional stays fixed while the functional on the sections is
pulled back by the alignment. `Conjugator.residualTarget` and
`residual_continues` do this for $w\epsilon^{-1}$. If $\epsilon$ represents
the other coset and $w$ lies outside the subgroup, `residual_mem` places
the residual representative in the subgroup.

`Conjugator.coefficient` assumes that both operators are realized by the
Weyl integrals with matching measures, the inducing action is smooth and
the source Levi is closed. By `eq_translate`, applying the residual
identity to $L(\epsilon)f$ gives
$$
C\Lambda(J_w f)=\Omega_{\epsilon\pi}(L(\epsilon)f).
$$
`coefficient_of_continuation` also works with an independently supplied
residual target continuation for the same inducing functional, cell,
compact model and regions. Uniqueness at zero identifies this target with
the one just pulled back. The residual coefficient identity is an input,
as in a reduction to the determinant one case.
