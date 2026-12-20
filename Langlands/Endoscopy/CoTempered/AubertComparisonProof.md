# The Aubert comparison on an induction

`Langlands.Endoscopy.CoTempered.aubertComparison` proves `AubertComparisonStatement` of [the Aubert comparison statements](AubertComparisonStatement.md). This is Corollary B.3.3 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, printed pp. 159–161, in the form used in §6.3. The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

An Aubert model `M` of the operator $A$ on $V$ carries an Aubert duality $D$, an identification $\iota$ of the dual of the tempered representation with $V$, and the transported image $B$ of the tempered operator $R$ (field `transports`). Here $\gg$ is composition in diagrammatic order, as in Lean.

## On one piece

An `AubertPiece` is the data of Corollary B.3.3 on part of the two representations. `AubertPiece.comp_dual` shows

$$
\mathrm{inXc}\gg\widehat{R}=\widehat{T\gg E}\gg\mathrm{inZc}.
$$

The field `dualX` gives $\mathrm{inXc}\gg\iota^{-1}=\iota_X^{-1}\gg D(\mathrm{inXt})$. The field `tempered` rewrites $D(\mathrm{inXt}\gg R)$ as $D((T\gg E)\gg\mathrm{inZt})$, and the field `dualZ` moves $D(\mathrm{inZt})$ through $\iota$.

`AubertPiece.proportional` applies `normalizedAubert` from the module `Langlands.Endoscopy.CoTempered.NormalizedAubertProof`. It uses the identification $\iota_Z$ followed by $\mu$ for the target. This gives $c\ne0$ with $\widehat{T\gg E}$ equal to $c\,(U\gg I(E'))$ along that identification, so $\widehat{T\gg E}=c\,(U\gg I(E')\gg\mu^{-1})$ along $\iota_Z$. With the field `coTempered`, $\mathrm{inXc}\gg A=(U\gg I(E')\gg\mu^{-1})\gg\mathrm{inZc}$, this yields

$$
\mathrm{inXc}\gg\widehat{R}=c\,(\mathrm{inXc}\gg A).
$$

Through `transports`, `AubertModel.piece_apply` turns this into $B(\mathrm{inXc}\,y)=c\,A(\mathrm{inXc}\,y)$ for all $y$. `AubertModel.piece_maps` shows that $B$ sends the image of $\mathrm{inXc}$ into the image of $\mathrm{inZc}$: by `comp_dual`, $B(\mathrm{inXc}\,y)=\mathrm{inZc}\,z$ with $z=\widehat{T\gg E}(y)$.

## The two cases

- **Ordinary.** The piece maps onto $V$, so $A=c^{-1}B$ on all of $V$. This is `OrdinaryProportionality A M.B c⁻¹`, and $c^{-1}\ne0$.
- **Componentwise.** For each $b$ the proof chooses the constant $c_b$ of piece $b$. The `SupportDecomposition` of $V$ for $\rho$ and $B$ takes `space`, `compl`, `swap`, `exchange` and `perm` from the given data. Its field `permutes` follows from three facts: a vector $x$ of `space b` is $\mathrm{inXc}\,y$ (field `covers`), $Bx$ lies in the image of $\mathrm{inZc}$ (`piece_maps`), and that image lies in `space (perm b)` (field `target`). On `space b`, `piece_apply` gives $Ax=c_b^{-1}Bx$, which is `ComponentwiseProportionality` with the constants $c_b^{-1}$. The decomposition has the given `space`, `swap` and `perm` by construction.

The constants are inverses of those of Corollary B.3.3. The corollary gives $\widehat{R}=c\,A$ for the dual $\widehat{R}$ of the tempered operator, while the comparison forms express $A$ as a multiple of $B=\widehat{R}$.
