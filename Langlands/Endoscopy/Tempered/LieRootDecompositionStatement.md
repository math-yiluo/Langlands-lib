# Rational Lie coordinates for a maximal torus

`Langlands.Endoscopy.Tempered.LieRootDecompositionStatement` constructs the coordinates used for each group in the proof of AGIKMS, Appendix D, Lemma D.3.1 (arXiv:2410.13504v3, pp. 185–187). The toral coordinate is the Lie algebra of the original torus. A subspace of the rational Lie algebra supplies the root coordinate. This is a structural step toward comparing the Weil indices.

Let $K/F$ be Galois with $K$ of characteristic zero. Let $i:T\to G$ be monic on underlying schemes, both groups affine and locally of finite type over $F$, with $T$ commutative. Assume $G_K$ is connected reductive and $j=i_K$ is a split maximal torus. Supply a root datum $D$ for $j$ and a finite Galois root set $R$ in the character lattice of $T_K$ consisting of exactly the roots of $j$. Write $a$ for the canonical extension of Lie vectors. A rational bilinear form $\beta$ and a symmetric, invariant, left separating geometric form $B$ are related by $B(ax,ay)=\beta(x,y)$ after extending the scalar on the right.

Then $\beta$ is left separating. There are a rational subspace $W$ and coordinates $E$ with inverse

$$
\operatorname{Lie}(T)\times W\longrightarrow\operatorname{Lie}(G),\qquad(s,w)\longmapsto di(s)+w.
$$

There is a `RationalRootSpace` $M$ for the canonical character action and $R$ on $W$. A geometric linear equivalence $f$ to the ambient space of $M$ preserves the pairing and takes each coroot vector of $D$ to the corresponding coroot vector of $M$ under the root identification. The toral map $t=f\circ a\circ di$ lands in weight zero, and $M$ embeds $w$ as $f(aw)$. Pairing the sums of the two components of $Ex,Ey$ in $M$ recovers the scalar extension of $\beta(x,y)$.

Compatibility of the two forms on rational vectors is an assumption. The construction is for one group and does not assert synchronization between two forms.
