# Comparing Haar measures in real bases

`SmoothModel.CoordinateHaar.measure A r` assigns mass $r^d$ to the unit parallelepiped of a real basis $A$ in dimension $d$. For $r\ne0$ this is an additive Haar measure. By `eq_map` it is the pushforward of $r^d$ times ordinary Lebesgue measure by the inverse coordinate map. `prod` uses additivity of dimension and the product basis formula for Haar measures.

This is a linear algebra extension of the normalization in `ArchimedeanRootMeasures` to different coordinate spaces. To compare a linear equivalence $L:E\to F$ with a target basis $D$, choose a bijection $j$ from the labels of $A$ to those of $D$. Let $U$ be the endomorphism of $F$ taking $D_k$ to $L A_{j^{-1}k}$. Then `map_measure` gives

$$ L_*\mu_{A,r}=|\det U|^{-1}\mu_{D,r}. $$

In `map_addHaar` the transported basis is first reindexed, which leaves its measure unchanged. The linear change of variables theorem for the resulting endomorphism gives `factor`, the inverse absolute determinant. The powers of $r$ match by invariance of dimension. When $L A_{j^{-1}k}=s_kD_k$ for real units $s_k$, `factor_of_units` computes this determinant on the rescaled basis. The factor is $1/\prod_k|s_k|$, in particular one for signs.
