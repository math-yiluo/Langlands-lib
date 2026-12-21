# The two Weil cochains for elliptic SL₂

`Langlands.Endoscopy.Cover.EndoscopicSL2.WeilStatement` computes the
cochains in the proof of Kaletha, *Covers of reductive groups and
functoriality*, §4.5, Proposition 4.5.1, pp. 66–67, through (4.5.1)
(`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).
The χ-cochain is the one in Langlands–Shelstad, *On the definition of
transfer factors*, §§2.5–2.6, especially the construction before Lemma
2.5.A and the embedding on PDF pp. 16–19
(`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).

## Relative coordinates

Take $E=F(\sqrt d)$ in characteristic zero. Use the quadratic relative
Weil presentation $E^\times\sqcup E^\times j$, with $j a=\bar a j$ and
$j^2=u\in F^\times$ outside the norm group. This is the crossed product
`Relative d u`. The sign group acts by conjugation on extension units and
by sign on the two lattices. The scalar cocycle contributes $u$ exactly
when multiplying two odd elements. Replacing $j$ by $b j$ multiplies
its square by $N(b)$, explaining the use of a nonnorm in the local
index-two setting. This computation uses that presentation directly,
without a comparison to a construction of the absolute Weil group.

## Root and auxiliary cochains

The positive root has coordinate $2$ as in [the coroot calculation](EndoscopicSL2.md).
The character and cocharacter pairing is integer multiplication. Use the
single orbit representative $2$, the single representative $1$ for the
stabilizer of the pair, the transversal $1,j$ for the positive stabilizer,
and the resulting gauge. `WeilStatement` includes `TransferFactor.IsChiChoice`
and `IsWeilChiDatum` for these data. The latter starts from
`EllipticSL2.IsChi`, the algebraic restriction $\chi|_{F^\times}=\kappa$.
Evaluating `TransferFactor.chiCochain` on the cocharacter generator gives
$c(a j^i)=\chi(a)^2$ for $i=0,1$. The square eliminates the sign from
$j^2$, giving an ordinary crossed homomorphism for the inversion action.

For the auxiliary torus use the two coordinates of
[the auxiliary embedding](EndoscopicSL2Aux.md). For any character $\eta$
of the extension units, set

$$
 r_1(a j^i)=(\eta(a),\eta(\bar a)\eta(u)^i).
$$

The formula uses the swap action, so the product of $r_1(j)$ with its
swap is $(\eta(u),\eta(u))$. The statement asserts the full cocycle law.
For the torus $H$ there are no roots contributing to $r_p^H$. The same
pinned section occurs in the ambient and endoscopic embeddings. In the
formula on p. 67 this leaves the inverse of the product of the image of
$c$ with $r_1$. Evaluation on the induced torus uses the first coordinate
on the relative kernel $E^\times$. Accordingly `thirdTwo` evaluates to

$$
 (\chi(y)^2\eta(y))^{-1} = \chi(y/\bar y)^{-1}\eta(y)^{-1}.
$$

These are algebraic identities for every such $\chi$ and $\eta$.
No existence or continuity assertion about χ-data enters the statement.
