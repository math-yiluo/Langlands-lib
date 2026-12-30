# Morphisms under the assembled Aubert functor

`InitialComponentMapsStatement` gives full faithfulness on finite-length objects of the assembled functor in `RationalRankDecomposition`. This is an internal step toward comparing Jacquet multiplicities under duality, motivated by the use of Aubert dual labels in AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2 and §7.3, printed pp. 122–129.

Let $G$ be a group with a topology, $H$ a locally compact nonarchimedean subgroup with index-two data $D$, and $E$ a rational realization of $H$ over a nonarchimedean local field. Take terminal data $C$ for $D$ on the roots of the chart of $E$ and a match $m$ of the rational realization with the family of $C$. Write $A$ for `m.assembled`, the full-group functor assembled from signed terminal quotients by restriction rank.

For any finite-length smooth complex representations $X,Y$ of $G$ in the specified universe, the map

$$\operatorname{Hom}_G(X,Y)\longrightarrow\operatorname{Hom}_G(AX,AY),\qquad f\longmapsto A(f)$$

is bijective. The restrictions of the two objects may have several ranks. This assertion concerns morphisms only. Essential surjectivity and comparison with normalized Jacquet functors are separate questions.
