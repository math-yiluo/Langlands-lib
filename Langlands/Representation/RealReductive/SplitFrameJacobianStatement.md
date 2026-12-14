# Determinant in a basis split by weight

`Langlands.RealReductive.SplitFrameJacobianStatement` considers a basis $b$ over a field with real weights $w$. Choose enumerations of the negative and positive indices by finite types $\alpha$ and $\beta$, and a basis $c$ of the zero-weight space indexed by a finite type $\gamma$. The two enumerated families followed by $c$ form a basis $C$.

Let $P$ project onto the negative coordinates of $b$. Suppose the first rows of a square matrix $M$ in this ordering are the negative coordinates of $JPC_j$ for an endomorphism $J$, in the chosen negative ordering. In the remaining principal block, require for each $k\in\gamma$ that either its row or its column vanishes off the diagonal. Then

$$\det M=\det(1+(J-1)P)\,\det M_{\beta,\beta}\prod_{k\in\gamma}M_{kk}.$$

This follows from block triangularity and the permutation expansion of the determinant. The two alternatives accommodate root coordinates and central directions respectively in a Cartan basis. The formula requires no nonvanishing assumption on the factors.
