# Orthogonality of toral and root components

In the proof of Lemma D.3.1 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin (arXiv:2410.13504v3, p. 187), the invariant forms decompose orthogonally along the torus and root spaces. `RootOrthogonalDecompositionStatement` obtains this decomposition from the weight spaces of the geometric Lie algebra and the rational comparison of the bilinear forms.

Work over an extension $K/F$ of characteristic zero. Fix a `RationalRootSpace` $M$ for $W$ on a finite Galois-stable root set closed under negation and excluding zero. Let $e:V\simeq S\times W$ be an $F$-linear equivalence and $t$ an $F$-linear map of $S$ into the zero weight space. Assume the rational bilinear form $\beta$ on $V$ separates on the left and becomes the geometric pairing of $M$ on the vectors $t(s)+M.\mathrm{emb}(w)$, where $(s,w)=e(x)$.

Then $e^{-1}(s,0)$ is orthogonal to $e^{-1}(0,w)$ for all $s,w$. The toral quadratic form $q_S(s)=\beta(e^{-1}(s,0),e^{-1}(s,0))/2$ has left-separating polar form. For every $q$ with `M.Restriction q`, one has
$$
 \beta(x,x)/2=q_S(s)+q(w).
$$
This conclusion uses the given linear decomposition and comparison, without assuming their orthogonality.
