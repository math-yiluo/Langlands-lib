# The quotient of the two normalizers of the mixed comparison

The module `Langlands.Endoscopy.CoTempered.MixedNormalizedRatio` proves the scalar part of the proof of Proposition 4.5.2 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local Intertwining Relations and Co-tempered A-packets of Classical Groups*, arXiv:2410.13504v3 (§4.5, the decomposition of the normalized intertwining operator on $\widehat\pi_{\psi'}\times\widehat{\mathcal I}_{\psi_0}$ "up to a scalar-valued meromorphic function which is holomorphic at $(s,s')=(0,0)$", with the reference to Lemma 1.7.3).

## Setting

Let $E=F$ or $E/F$ quadratic, with `lift : Option (QuadraticWeilLift F E)` giving the conjugation $c$ in the quadratic case. Take a family $X_1,\dots,X_n$ of nonarchimedean A-representations of $W_E\times\mathrm{SL}_2\times\mathrm{SL}_2$ and an index $k$. Write $\widehat X_j$ for the interchange of the two $\mathrm{SL}_2$ factors (`swapRep`), $X_k^A$ for the diagonal restriction inflated in the Arthur factor (`diagonalA`), and ${}^cB$ for `MixedCross.conjRep lift B`. With $\gamma(B,C)$ the modified gamma function `MixedCross.gamma` of the tensor product of the associated L-representations, the Library defines (`MixedSign.normalizer`)

$$
a(s)=\Big(\prod_{j\ne k}\gamma(\widehat X_j,{}^c\widehat X_k)(s)\Big)^{-1},\qquad
b(s)=\Big(\prod_{j\ne k}\gamma(\widehat X_j,{}^cX_k^A)(s)\Big)^{-1},
$$

the normalizers at the interchanged block and at the diagonal restriction.

## Results

- `MixedSign.normalizer_div_normalizer`: for every $s$, $b(s)/a(s)$ equals `MixedCross.transition lift ψ μ X k s`, the product over $j\ne k$ of $\gamma(\widehat X_j,{}^c\widehat X_k)(s)/\gamma(\widehat X_j,{}^cX_k^A)(s)$. This is the identity $x^{-1}/y^{-1}=y/x$ followed by distributing the quotient over the finite product; it holds at every point, including the points where a factor vanishes.
- `MixedSign.transition_extendsAtZero`: if every $X_j$ has a parity $\varepsilon$ (`HasParity` for the trivial conjugation data when `lift = none` and for `q.aData` when `lift = some q`), then the transition extends holomorphically to $0$ (`ExtendsAtZero`) with a value $c\in\{1,-1\}$.
- `MixedSign.normalizer_div_extendsAtZero`: under the same hypothesis, $s\mapsto b(s)/a(s)$ extends holomorphically to $0$ with a value $c\in\{1,-1\}$; in particular the value is nonzero.

The auxiliary lemmas say that conjugate self-duality for the conjugation of the lift (`MainDiagram.weilAction lift`, extended trivially to the $\mathrm{SL}_2$ factors) passes from a block with a parity to its interchange (`isConjugateSelfDual_swapRep`), its diagonal restriction (`isConjugateSelfDual_diagonalA`), its conjugate (`isConjugateSelfDual_conjRep`) and its associated L-representation (`isConjugateSelfDual_associatedArtinRep`), and that a tensor product of two conjugate self-dual L-representations carries a `ConjugatePairing` (`nonempty_conjugatePairing_tensorL`). `normCharacter_weilAction` and `diagonal_weilAction` record that the conjugation preserves the norm character and the diagonal element of the Artin norm, and `artinLambda_conjRep_swapRep` that ${}^c\widehat X_k$ and ${}^cX_k^A$ have the same restriction $\lambda$ along the diagonal $\mathrm{SL}_2$ (this holds by definition).

## Proof

Fix $j\ne k$ and put $U_j=\widehat X_j\otimes{}^c\widehat X_k$ and $V_j=\widehat X_j\otimes{}^cX_k^A$ (tensor products of the associated L-representations). The factor of the transition at $j$ is $\gamma(U_j)/\gamma(V_j)$ by definition of `MixedCross.gamma`.

1. A parity of $X_j$ gives a nondegenerate invariant pairing, hence (by `conjugateDualityPairing`) an invertible matrix $J$ with $J\,X_j(g)=({X_j(c\,g)}^{-1})^{\mathsf T}J$. The same matrix works for $\widehat X_j$, $X_j^A$ and ${}^cX_j$, since each is $X_j$ composed with a homomorphism commuting with $c$. For the associated L-representation one evaluates at the diagonal element of the Artin norm, which $c$ fixes (`QuadraticWeilLift.diagonal_action`).
2. The Kronecker product of the two matrices shows that $U_j$ and $V_j$ are conjugate self-dual, and `invariantPairing_iff` turns this into a `ConjugatePairing` for $c$.
3. The restrictions $\lambda_{U_j}$ and $\lambda_{V_j}$ coincide because those of ${}^c\widehat X_k$ and ${}^cX_k^A$ do, so the identity matrix intertwines them.
4. `normalizedGamma_product_order`, the Library's form of AGIKMS Lemma 1.7.3 for a finite product (with the inputs `wdCorrectionSubquotient` and `gammaSign`), now shows that $\prod_{j\ne k}\gamma(U_j)/\gamma(V_j)$ extends holomorphically to $0$ with value $(-1)^{N}$, where $N$ is the sum over $j\ne k$ of the differences of the orders at $s=0$ of $L(1+s,U_j)$ and $L(1+s,V_j)$ (`artinOrder`). A power of $-1$ with integer exponent is $1$ or $-1$ according to the parity of the exponent.
5. For the normalizers, the holomorphic extension of the transition is also one of $b/a$, because the two functions agree at every point by `normalizer_div_normalizer`.

Only the parity of each block is used. Temperedness, the shape of $X_k$ and the representation-theoretic data of Proposition 4.5.2 do not enter.
