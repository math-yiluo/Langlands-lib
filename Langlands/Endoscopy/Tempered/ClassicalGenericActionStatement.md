# From the tempered Levi identity to the generic action

`Langlands.Endoscopy.Tempered.ClassicalGenericActionStatement` is a conditional form of the classical-group comparison invoked immediately before Theorem D.2.1 of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 181–182. It combines the defining normalization on p. 30 with the calculation in Lemma 6.3.1 on pp. 106–107 and Theorem 1.8.1(1) on p. 27. The conclusion uses precisely the predicate `FixesGeneric` of `GenericCoefficientStatement`.

## Coordinates and inputs

Work with a proper Levi of an index $G_0$ in `Classification.Index` and an induced model $P$ in a locally profinite group $G$. The comparison concerns a lift $w$ normalizing this Levi. Its conjugation action has finite order on the Levi. Product coordinates $\alpha$ preserve the specified measures and carry that action to the given factor automorphisms. One coordinate $r$ is residual. Every other coordinate is a cycle of $\mathrm{GL}_{n_i}$ blocks, of length $\mathrm{len}_i+1$. A bijection `pos` accounts for each position in the original block list, so repeated sizes are retained. The cycle signs are supplied in these coordinates. `SignedCyclesStatement` describes the signed permutation calculation that motivates this organization.

The finite nonempty index set $J$ represents the fixed inducing classes. Each $\pi_a$ is identified by $e_a$ with the pullback of an external tensor product of admissible irreducibles. These products are pairwise inequivalent. The given $A_a$ intertwines the inverse pullback `w.act` with $\pi_a$, as in the diagram on p. 30. The Whittaker datum on the Levi contains each factor axis with the indicated restricted character. The transfer inputs are as follows.

* `IsResidualSlot` specifies the residual action and the grouped weights $c_a$, with a separate trivial endpoint. The ECR2 and additional tensor relations are required only in strictly smaller degree.
* `IsGLCycle` specifies the action, subgroup axes and test transport for each cycle and fixed class. It requires a one-block character identity for the identity or pinned twist and normalization on a generator of the Whittaker line. In the principal twisted case the spectral comparison is the one treated by `PrincipalBlockStatement`. For a composite endoscopic datum the corresponding twisted GL identity is an independent input. The statement makes no assumption that arbitrary tempered GL parameters are irreducible or individually self-dual.
* For tests $f_i$ with matched values $z_i$ one assumes the defining **sum** identity on the Levi,

$$
\sum_a c_a\operatorname{tr}\left(\pi_a\bigl(\alpha^*(\otimes_i f_i)\bigr)A_a\right)=\prod_i z_i.
$$

This requires the product calculation of endoscopic transfer for the chosen datum. The hypotheses do not identify the individual maps. Construction of the coordinates, packet restriction, transfer matches and the one-block identities for concrete data is outside this implication.

## Operator and generic constituent

The residual and all individual GL degrees are strictly smaller than $G_0$ in standard degree. There are units $p_a$ and factor extensions $T_{a,i}$ such that

$$
e_a A_a=p_a\left(\bigotimes_i T_{a,i}\right)e_a.
$$

The factor maps, with $p_a$ included only on the residual factor, fix all their Whittaker functionals. Every Levi Whittaker functional $\omega$ satisfies $\omega\circ A_a=\omega$. The comparison uses the nonzero grouped weights from the residual calculation and twisted character independence for the pairwise inequivalent products. It also identifies the linear maps for a second lift differing on the right by an element of the Levi center if its paired maps satisfy the same sum identity. Such lifts induce the same conjugation on the Levi, as in the central discrepancy on p. 24. This compares the paired Levi maps, with the transfer convention fixed. It does not assert equality of unnormalized Weyl integrals for arbitrary representatives.

Use the connected setting of §D.2, including $\mathrm{SO}_{2n}$ and lifts in that group for Remark D.2.2. Thus the analytic input is `Lift.WhittakerEquation`, the ordinary branch of Theorem 1.8.1(1). An outer action on the **residual** factor is still allowed. For every induction admitting a nonzero Whittaker functional, assume multiplicity one on it and on the induction of its translate, smooth inflation of the translated representation, a nonzero Levi functional and Jacquet values $\Omega,\Omega_w$ for that same Levi functional with $\Omega\ne0$ and $\Omega_w\circ R_a=\Omega$. `JacquetValue` permits independent lines of continuation, with the long representative in the corresponding subgroups of flatness. The parabolic and integration domain are closed, the open-cell map is an open embedding and the character has open kernel on the domain.

The open-cell comparison gives $\Omega\circ P.\mathrm{map}(A_a)=\Omega_w$ from the Levi equation. Consequently the self-map $P.\mathrm{map}(A_a)\circ R_a$ fixes each generic summand of the indicated splittings pointwise. With the unique generic inducing class hypothesis of `GenericCoefficientStatement`, this gives the scalar one on the unique generic constituent. Neither the ambient endoscopic proportionality nor its constant enters the comparison.
