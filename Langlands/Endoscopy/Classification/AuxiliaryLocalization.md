# Localization of a weighted component comparison

`Provisional.AuxiliaryLocalization` describes the component calculation after fixing supplementary places, with the distinguished and remaining auxiliary tests still variable. The model is Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.8)–(7.4.14), pp. 419–422, and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, (8.4.8), p. 240. Arthur uses an isomorphism and chooses a supplementary tuple with character the product of the inverse epsilon character and the inverse desired character. The finite calculation here allows any surjective additive map $q:G\to H$, where $H$ is the **full** local component quotient of the table.

Write $s$ for the shift, $\epsilon$ for the global character, and $\tau$ for the fixed coefficient. The prescription $\tau(y)=\epsilon(-y)\chi(-q(y))$ gives `cancel` by character multiplication. For any complex function $F$ on $H$, `average` gives

$$
 |G|\sum_{b\in H}F(b)=|H|\sum_{y\in G}F(q(s+y)).
$$

It sums $F(q(s+y)+b)$ in both orders. Translation in $H$ handles the first sum. Choosing a preimage of each $b$ makes the second translation a permutation of $G$.

`comparison` assumes a finite weighted spectral identity with coefficient $d/|G|$ on the component sum of $\epsilon(s+y)T_y(f,t)$. The separate factorization hypothesis identifies $T_y(f,t)$ with $Z_{q(s+y)}(f)U_{q(s+y)}(t)\tau(s+y)$ for provisional values $Z$ and an `AuxiliaryFamily` $U$. Applying the two lemmas gives `AuxiliaryComparison` with coefficient $d/|H|$ and unchanged spectral rows. `SpectralRows.Admissible` keeps the factor $d$ separate from localization. For $d=2$ it requires a free involution preserving weights and both sets of labels.

This reduction supplies neither a global trace identity nor the choice of supplementary places. In particular the hypotheses require the full quotient and all table tests, including for even orthogonal groups. An identity on the determinant kernel and connected tests alone does not supply them. No identification of the proposed local packet with the table entry is required.
