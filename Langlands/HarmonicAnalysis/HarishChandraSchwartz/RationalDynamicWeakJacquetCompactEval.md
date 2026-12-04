# Compact evaluations of a regular weak branch

Let \(G\) be a connected reductive group scheme over a nonarchimedean local field, affine and locally of finite type. Let \(\chi\) be a cocharacter with dynamic parabolic \(P\), opposite parabolic \(\bar P\) and Levi \(M\), and let \(K\) be a compact open subgroup with \(G = PK\). Let \(A\) be a smooth representation of \(M\), \(z\) an unramified character, and \(B = A \otimes z\) the twist `twistObject χ z A`. Write \(I\) for normalized induction from \(P\).

## The compact picture of a coefficient tensor

Assume \(B\) is admissible. Let \(\pi\) be a smooth representation of \(G\) and \(E : \pi \cong I(B)\) an equivalence. `compactCellCoefficientPicture` is the linear equivalence from the coefficient tensors \(\pi \otimes \tilde\pi\) to the compact fibre `compactFiber`, the tensor product of the compact induction pictures (`CompactInductionPicture`) of \(A\) and of \(\tilde A\) over \(K\). On the first factor it applies \(E\), the Levi-normalized form of \(I(B)\) and the compact restriction `compactEquiv`. On the second factor it applies the compact dual chart `compactCellDualChart`, the Levi-normalized form of \(I(\tilde B)\) and the dual compact restriction `dualCompactEquiv`. The dual chart integrates against the Haar probability of \(K\). The dual compact restriction includes the inverse twist by \(z\).

`compactCellCoefficientPicture_coefficient` shows that the ambient coefficient of a tensor \(w\) is recovered from its compact picture. Pull the picture back by the compact tensor equivalence `compactTensorEquiv` and apply the Levi coefficient map `leviCoefficientMap` of the induction of \(B\). This map is built with the Haar probability of \(K\) and with the ambient and parabolic modular characters. The result is `coefficientTensorMap π w`. The proof checks this on pure tensors \(v \otimes \ell\), where both transports reduce to the integral dual pairing.

`compactCellCoefficientPicture_eq_of_coefficient` assumes in addition that \(I(B)\) is irreducible. If an element \(v\) of the compact fibre has the same Levi coefficient as the ambient coefficient of \(w\), then \(v\) is the compact picture of \(w\). The proof applies `coefficientTensorMap_injective`, the injectivity of the coefficient tensor map of an admissible irreducible representation, to \(I(B)\), which is admissible because \(B\) is.

## Untwisting

`untwistWeakBranchTensor` is the linear equivalence from the coefficient tensors of \(B\) to those of \(A\). It is the identity on the first factor and the dual twist equivalence `dualTwistEquiv` on the second. `coefficientTensorMap_untwistWeakBranchTensor` shows that for every coefficient tensor \(w\) of \(B\) and \(m \in M\), the coefficient of \(w\) at \(m\) is \(z(m)\) times the coefficient of its untwisted tensor at \(m\). Here \(z(m)\) is the value `parameterTransport χ z` at \(m\).

## Evaluations

The last part assumes the relative root reflection statement and the central split torus statement, the factorization \(G = \bar P K\), and a forward continuation `p` of the opposite intertwining family of \(\tilde A\). It also fixes an open nonempty set of unramified characters in the forward full domain region and assumes that \(z^{-1}\) lies in the regular region of `p`.

`compactCellContinuedDualValue_compact` reads the continued dual value of an element \(\ell\) of \(I(\tilde B)\) in the compact picture. After the dual twist equivalence, it is the evaluation at the identity (`compactPictureEvalOne` for \(\bar P\)) of the continued compact operator of `p` at \(z^{-1}\), applied to the compact restriction of \(\ell\). The proof uses the published identity `continuedInductionIntertwiner_compact` between the continued ambient operator and the continued compact operator.

`compactCellCoefficientPicture_eval` takes linear maps \(f : \pi \to B\) and \(l\) from the smooth dual of \(\pi\) to that of \(B\) with \(f(v) = (E v)(1)\) and with \(l(\ell)\) the continued dual value of the compact dual chart of \(\ell\). For every coefficient tensor \(w\) of \(\pi\) it shows that applying evaluation at the identity on the first factor and the continued compact operator followed by evaluation at the identity on the second factor to the compact picture of \(w\) gives the untwisted tensor of \((f \otimes l)(w)\). The proof checks pure tensors using `compactCellContinuedDualValue_compact` and extends by linearity.

These are compact-picture identities for the two evaluations in Waldspurger, Proposition V.1.1, pp. 289–292, and for the weighted coefficient in Corollary V.2.3, p. 294. [La formule de Plancherel pour les groupes p-adiques](https://doi.org/10.1017/S1474748003000082)
