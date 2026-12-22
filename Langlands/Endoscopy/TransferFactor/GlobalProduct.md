# Global data for the relative and absolute product formulas

The definitions in `Langlands.Endoscopy.TransferFactor.Global` follow
Langlands and Shelstad, *On the definition of transfer factors*,
`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`,
§§3.7, 6.2–6.4, especially (6.3.1), (6.3.2) and the paragraphs before
Theorem 6.4.A.

`PairData` fixes a rational admissible torus embedding for a strongly
$G$-regular image $\gamma_H$ of an adelic point $\delta$, with a dual
embedding, the restriction of $s_T$ and the single-torus class of §6.3.
The four families in `PairData.part` occur in the order
$$A_v=\Delta_I^{(v)}\Delta_{II}^{(v)}\Delta_2^{(v)}\Delta_{IV}^{(v)}.$$
`IsRootFamily` uses a finite Galois splitting field of this torus, its
geometric roots and transported endoscopic roots, and the character
values of the rational image. It uses `deltaII` and `deltaIV`
from `TransferFactor.Toral`, with the ordinary
modulus squared in the complex case as in `RootProductStatement`.
The splitting and Weil terms have the presentations in
`TorusProductStatement`. Only the common rational point and the torus
are needed from the Weil presentation. Each of the four individual
product calculations allows its own auxiliary choices.

For the current pair $a$ and a second pair $b$, `RelativeData` specifies
$U$ and $s_U$ with both required restrictions. The local classes and
$\mu$ arise from the same adelic cocycle as in `TorusLocalization`.
Here $\mu$ is the product of the image of the **inverse** class of $a$
with the image of the class of $b$. Set $z_v=\langle\mu_v,s_{U,v}\rangle$.
The relative factor in `RelativeData.factor` is
$$A_v(a)A_v(b)^{-1}z_v.$$

`IsNormalizedFamily` fixes a rational reference pair $b$ and numbers $B_v$
equal to one almost everywhere and of product one. At fixed $\gamma_H$
it asks for presentations giving
$$\Delta^{(v)}(\gamma_H,\delta_v)=B_v A_v(a)A_v(b)^{-1}z_v$$
for all adelic images. At each finite place the three pieces must also
have simultaneous witnesses in the local inner form construction, by
`IsFiniteComparison` in
`TransferFactor.LocalComparison`. At infinity the presentation uses the
toral expressions themselves, including the archimedean Tate pairing.
This condition includes the comparison of the local data with the
specified global data. Its existence for independently chosen local
representatives is separate from the product formula.
