# Regular weak expansion by actual continued evaluations

## Central characters of square-integrable objects

`exists_unitaryScalarRestriction_of_squareIntegrable` concerns a representation \(\rho\) of a topological group \(H\), square integrable modulo a normal central subgroup \(Z\) for a Haar measure on \(H/Z\). For any homomorphism \(j\) from a commutative group into the centre of \(H\), it gives a unitary character \(c\) with \(\rho(j(a)) = c(a)\) for all \(a\). The character is the unitary central character in the definition of square integrability, composed with \(j\).

## The expansion

Let \(G\) be a smooth connected reductive group scheme over a nonarchimedean local field, affine and locally of finite type. Let \(\chi\) be a cocharacter with dynamic parabolic \(P\), opposite parabolic \(\bar P\) and Levi \(M\), and let \(t\) be a unit with \(t^n \to 0\). Let \(\pi\) be an admissible smooth representation of \(G\) and \(K\) a compact open subgroup with \(G = PK = \bar P K\). The relative root reflection statement and the central split torus statement are hypotheses.

`dynamicWeakCoefficientTensor_eq_sum_of_continuedBranches` takes a finite index set of branches \(s\). For each branch it takes a smooth representation \(A_s\) of \(M\), an unramified character \(z_s\), opposite scalar data `OppositeScalarData` for \(\tilde A_s\) whose forward continuation is regular at \(z_s^{-1}\), and an equivalence \(E_s\) of \(\pi\) with the normalized induction from \(P\) of \(B_s = A_s \otimes z_s\). It assumes:

- each \(B_s\) is admissible and irreducible, and \(B_s\) and \(B_{s'}\) are inequivalent for \(s \ne s'\);
- each \(\chi(t)^n\) acts on \(B_s\) by a scalar \(\psi_s(n)\) of absolute value one;
- the unitary weight part of the normalized Jacquet module of \(\pi\) along the contracting powers of \(\chi(t)\) has length at most the number of branches.

For every coefficient tensor \(w\) of \(\pi\) and \(m \in M\), the dynamic weak coefficient `dynamicWeakCoefficientTensor` of \(w\) at \(m\) equals

\[
\sum_s \gamma^{-1}\, z_s(m)\, c_{A_s}\bigl((\mathrm{ev}_1 \otimes \mathrm{ev}_1 \circ J_s)(w_s)\bigr)(m).
\]

Here \(\gamma\) is the real open-cell constant `gammaReal χ K hK`, \(w_s\) is the compact picture `compactCellCoefficientPicture` of \(w\) along \(E_s\), and \(\mathrm{ev}_1\) is evaluation at the identity in the compact pictures for \(P\) and \(\bar P\). \(J_s\) is the continued compact operator of the forward continuation at \(z_s^{-1}\), and \(c_{A_s}\) is the coefficient tensor map of \(A_s\).

The proof chooses a nonzero dual vector of each \(B_s\); it exists because the contragredient of an irreducible admissible representation is irreducible. `exists_dynamicWeakJacquetBranch` gives the ordinary and continued Jacquet maps of each branch with the inverse-gamma normalization. The published Jacquet expansion `dynamicWeakCoefficientTensor_eq_sum_of_JacquetMaps` then writes the weak coefficient as a sum over the branches. `compactCellCoefficientPicture_eval` computes both evaluations in the compact picture, and `coefficientTensorMap_untwistWeakBranchTensor` removes the twist on the inducing carrier, leaving the character value \(z_s(m)\).

This combines the regular Jacquet argument and the compact-cell calculation of Waldspurger, Proposition V.1.1, pp. 289–292. [La formule de Plancherel pour les groupes p-adiques](https://doi.org/10.1017/S1474748003000082)
