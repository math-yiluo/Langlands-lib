# Transposing the series pairing

Under the hypotheses of `seriesPairing`, write $E_T$ for that pairing and $b_T$ for pullback by `schemeEvaluation`. The linear map `transposePairing` is characterized by
$$Q_T(y,b_T z)=E_{T^D}(z,y).$$

To see that $b_T$ is onto, flip $E_T$ and follow it by the inverse of $E_{T^D}$. The flip is injective by `FiniteDieudonneModule.dual_separates`. Composing further with the injective $b_T$ gives an injective endomorphism of an Artinian module, hence a surjection. This allows use of the inverse of $b_T$ in defining $Q_T$. The same separation argument shows that $Q_T$ is injective.

Frobenius and Verschiebung commute with $b_T$ and are adjoint in $E_{T^D}$ with mutually inverse twists, giving the operator identities for $Q_T$. Naturality follows from the naturality of scheme evaluation and of the original pairing. Finally the triangle identity supplies the preimage of $y$ under $b_{T^D}$ as pullback by the dual of scheme evaluation. Naturality of $E$ then gives $Q_{T^D}(z,y)=E_T(y,b_T z)$.
