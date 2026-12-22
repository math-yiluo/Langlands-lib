# Classes in the image of the Jacquet comparison

Let $r,i$ be the restriction and induction in the fixed coarse Levi coordinates of a comparison, and $J$ a second normalized Jacquet functor written in coordinates on the same group $B$. Given a natural transformation $\eta:\mathrm{Id}\to Ji$, `Comparison.jacquetMap` is the composite

$$T_C(k)r\xrightarrow{\eta} JiT_C(k)r\longrightarrow JT_D(|J_D|-|I_C|+k),$$

where $I_C,J_D$ are the two root sets. The second arrow is obtained from the signed terminal map. This is an auxiliary construction for the compatibility with parabolic functors in AGIKMS, Appendix B.2.

Suppose $S$ is stable under left multiplication by the coarse Levi. Assume for every smooth $B$-representation $Y$ that the Jacquet class of every section of $iY$ supported in $S$ belongs to the image of $\eta_Y$. For each face index, `jacquetMap_range` puts the Jacquet class of the corresponding terminal contribution of $F$ in the image of the composite whenever $F(g)=0$ for $ng\notin S$.

Indeed, `sectionLift` has support in $S$. Applying the signed summand formula to this lift cancels the inverse comparison and leaves the original contribution times the face sign. The hypothesis on $\eta$ supplies a preimage of the lift's class. Multiplying that preimage by the inverse of the nonzero face sign gives the required vector. This argument gives an inclusion in the image and does not require that these classes span the target.
