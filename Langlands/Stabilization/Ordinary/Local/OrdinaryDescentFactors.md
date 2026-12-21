# The support of ordinary descent and the stable index

`Langlands.Stabilization.Ordinary.Local.OrdinaryDescentFactorsStatement`
compares the two criteria for the support of the descent factor. It
specializes the conventions of [local weighted descent](../../Local/Weighted/DescentCoefficients.md)
to the identity automorphism on the split components. It also gives the
vanishing used to remove the ambient term in Arthur, *A stable trace
formula III. Proof of the main theorems*, §3, pp. 34 and 38
(`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).

The sources for the coefficients are Arthur, *On the transfer of
distributions: weighted orbital integrals*, §4, p. 38, §6, (6.1), p. 55,
and §7, (7.1)–(7.3), p. 62 in the registered preprint
(`arthur-1999-transfer-distributions-weighted-orbital-integrals`, SHA-256
`5eece5d858930ec1a532c6dbeda60003098b043b46274faa429727791066aefc`),
and Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, II.1.7 and II.1.14(b), printed pp. 185, 199, 233–234
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

## Normalization

Put $G_0=\mathfrak a_G$, $R_0=\mathfrak a_{R_1}$,
$M_0=\mathfrak a_M$ and $L_0=\mathfrak a_{L_1}$ in a common finite
dimensional Euclidean space, with $G_0\subseteq M_0,L_0\subseteq R_0$.
With identity twist the fixed split components are the entire split
components. The inner product is the same on every subspace. Write
$X^Y=X_0\cap Y_0^\perp$. The `descentD` of the weighted module uses the
volume of the image of a unit cube under addition
$R^M\oplus R^L\to R^G$, with zero value if this is not an isomorphism.
It is nonzero exactly when $M^G\oplus L^G=R^G$. Thus the condition
in `descentE` may be omitted, giving

$$
 e^G_{R_1}(M,L_1)=d^G_{R_1}(M,L_1)/[Z_M\cap Z_{L_1}:Z_G].
$$

In (7.1), take the images of the **full** fixed dual centres in a
common group, with $\Gamma$ for $M,G$ and $\Gamma_1$ for $L_1,R_1$.
The subgroup $Z_G$ lies in the intersection and the relative index is
finite on the contributing pairs. With the same Galois action throughout
and the corresponding substitution of Levi indices one gets (6.1).
The algebraic identity is stated for arbitrary subgroups using
`ZG.relIndex (ZM ⊓ ZL)` and Lean's division in $\mathbb R$. Finiteness
or the choice of the embeddings in a particular group is a separate
geometric issue.

For $M_0\subsetneq R_0$ and $L_0=G_0$, both factors are zero. This is
the case relevant to induction of an orbital class from a proper Levi of
$M$ with ambient summand $L=G$. The comparison concerns the coefficients
only and does not require the weighted orbital identities.
