# A rational pinning from the prescribed lowering vector

`Langlands.Endoscopy.Tempered.RationalLoweringStatement` concerns an
$F$-splitting $P$ over an algebraically closed extension $K$ of
characteristic zero. Its torus is affine. Use simple vectors $X_a$
and opposite vectors $y_a$ normalized by $[X_a,y_a]=d a^\vee(1)$.
For nonzero $b_a\in K$ suppose that

$$
Y=\sum_a b_a^{-1}y_a
$$

is fixed by the action of all $F$-automorphisms of $K$ on the geometric
Lie algebra. Then there are positive integral coefficients $c_a$ of the
positive coroot sum in the simple coroots and a rational splitting $Q$
with the same based torus, with root vectors $c_a b_a X_a$ and with
`Ngo.principalMinus` equal to $Y$. The scalars satisfy
$\sigma(b_a)=b_{\sigma a}$.

This derives the rationality needed for the principal slice at the
Whittaker vector of AGIKMS, Appendix D.3, proof of Lemma D.3.1, by
taking $b_a=\beta(X_a,y_a)$. The vector itself is assumed fixed, as
holds for the geometric image of a rational vector. The additional
$c_a$ factors concern the auxiliary raising pinning used to define the
principal triple. No change of transfer factor is asserted.
