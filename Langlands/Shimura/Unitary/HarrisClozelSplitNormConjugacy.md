# Unitary conjugates of split local twisted norms

At a split finite place \(v\) of the totally real field \(E\), the completed unit group of the division algebra is the product of the two groups above \(v\). In the coordinates `splitFactorPoints` the inverse involution acts by \((y_1,y_2)\mapsto(\varphi(y_2),\varphi^{-1}(y_1))\), where \(\varphi\) is the map induced by the involution between the two completed factors.

The unit `splitPlaceNormConjugator` has coordinates \(x=(1,y_2)\). The theorem `splitPlaceNormConjugator_mem_unitary` computes the conjugate of the norm \(y\,\theta(y)\) by \(x\) as \((y_1\varphi(y_2),\varphi^{-1}(y_1)y_2)\). This belongs to the graph of \(\varphi^{-1}\), which is fixed by the inverse involution. The theorem `hasRegularNormUnitaryEmbeddingAt_split` applies the pointwise conjugation criterion in `HarrisClozelRegularNormEmbeddings` to produce an embedding of the completed regular norm centralizer.

## Origin

This is a calculation with `splitFactorPoints_involution_fst` and `splitFactorPoints_involution_snd` in `HarrisClozelSplitUnitaryPoints`. The factor exchange is the split-place situation of §4.4, printed p. 128, in Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), registered as `clozel-1991-selfdual-galois`.
