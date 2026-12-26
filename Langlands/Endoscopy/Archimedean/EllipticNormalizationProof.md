# Proof of normalization of elliptic lifts

`ellipticNormalization` proves `EllipticNormalizationStatement`, the parametrization in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 429, for the elliptic lifts defined in `EllipticParameter`.

## Preservation of ellipticity

The phase changes only the normalizing operator and preserves essentiality. For an imaginary twist the height character has modulus one. Its restriction to the zero Levi is trivial by `Height.character_eq_one_of_mem_zeroGroup`. The inducing action therefore agrees with the original action on the zero group of the Levi and on its maximal compact subgroup. This gives equality of the compact intertwiner spaces and of the spans of compact orbits, so admissibility and the set of compact-finite vectors are unchanged. On the zero group the square-integrable coefficients agree for the same Haar measure. The closed invariant subspaces are unchanged because the character values are nonzero. This proves preservation of the unitary irreducible discrete series condition.

The Weyl stabilizer is unchanged because the character takes equal values on conjugate elements. The zero Levi representations are equal, and the exponent becomes $\nu+\mu$ for the restriction $\mu$ of the height pairing. This exponent is imaginary since the exponential of $\mu$ has norm one, and the split exponential $\exp Y$ acts on the twisted representation by $e^{\mu(Y)}e^{\nu(Y)}=e^{(\nu+\mu)(Y)}$. Using `Height.compare_action` and `commutingOperators_equiv` from the module `HeightInductionProof`, transport the commutant basis to the new induction. Together with preservation of essentiality under scalar modification, this gives `IsElliptic.twist`. The first assertion of the statement follows by applying `IsElliptic.phase` and then `IsElliptic.twist`.

## Recovering the split character

For a lift with normalizing point $\gamma$ and a real coordinate vector $x$, consider the set of $Y$ in the Levi split Lie algebra satisfying
$$
\operatorname{ad}(\gamma)(\exp Y)=\exp Y,\qquad H(\exp Y)=x.
$$
By regularity the exponentials in the first equation are precisely the fixed split subgroup. The split-coordinate bijection gives a unique such group element and `splitCoord_splitPartExp` gives uniqueness of $Y$. The resulting relation is additive and closed by continuity of the automorphism, height and split exponential. The auxiliary lemma `linear_graph` proves that its solution map $L$ is real-linear. Indeed it is additive, hence rational-linear. For fixed $x$ the set of real $a$ with $(ax,aLx)$ in the graph is closed and contains all rationals.

Taking $z_i=\nu(L e_i)$ gives an imaginary parameter. Expansion in the standard basis proves $\nu(Y)=\sum_i z_i H_i(\exp Y)$ on the fixed split subgroup. Thus twisting by $-z$ kills the split character. The result is still elliptic by the first part and twisting back gives a lift conjugate to the original one by `twist_laws`. Finally `TrivialOnSplit.twist_conjugate_iff` gives uniqueness of the parameter and of the normalized conjugacy class.
