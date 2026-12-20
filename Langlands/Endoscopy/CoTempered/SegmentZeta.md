# A string of twists and its Deligne block

`SegmentZetaStatement` gives the single-eigenvalue telescoping step of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.3, pp. 126–127. It uses the elementary term `Parameter.blockTerm` for a modified gamma factor after removing its Weil epsilon contribution.

Fix $q>1$, $z\ne0$, a doubled twist $a\in\mathbb Z$ and a positive length $d$. Write $R=\sqrt q$. The $d$ terms of length one have spectral arguments $zR^{-(a+2i+1-d)}$ for $0\le i<d$. The comparison term has argument $zR^{-a}$ and length $d$. On a punctured neighborhood of zero that comparison term is nonzero and the quotient of the product by it equals `rawZetaTerm q z a d`. The formula concerns these explicit functions and requires no unitarity or self-duality of the spectral class.
