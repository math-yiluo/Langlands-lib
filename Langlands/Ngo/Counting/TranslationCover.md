# Detecting disjoint open copies by rational points

`TranslationModel.disjoint_cover_of_bijective` detects the decomposition
used in the geometric translation count after extending scalars to an
algebraic closure. Let $K$ be algebraically closed, let $Y$ be locally of
finite type over $K$, and let $j_t:X\to Y$ be a family of open immersions
of $K$-schemes. Suppose $(t,x)\mapsto j_t(x)$ is a bijection from the
disjoint union of the $X(K)$ onto $Y(K)$. Then the images of the $j_t$ on
underlying spaces are pairwise disjoint and cover $Y$.

The proof uses the Jacobson property of $Y$ and
`ClosedRationalPoints.exists_rationalPoint_of_isClosed`. A nonempty
intersection of two images is open and contains a closed point, hence
a $K$-point. Its map from the one-point spectrum factors through each
open immersion by `IsOpenImmersion.lift`. Injectivity then identifies the
indices. The complement of the union is closed, so if nonempty it too
contains a $K$-point, contradicting surjectivity. No finiteness of the
index set or reducedness assumption is needed.
