# Reduction of the realization of matrix L-group isomorphisms

## The statement

`DualIsomorphismRealizationReductionStatement` is the implication
$$\text{(A)}\ \wedge\ \text{(B)}\ \Longrightarrow\ \texttt{DualIsomorphismRealizationStatement}$$
([`DualIsomorphismRealization`](DualIsomorphismRealization.md)), where (A) and (B) are the following two statements of the Library.

- (A) `StandardModel.MatrixMaximalTorusConjugacyStatement` (module `Langlands.Stabilization.StandardModel.MatrixTorusConjugacy`). Let $G\subset\mathrm{GL}_n(\mathbb C)$ be a Zariski-closed subgroup that is connected in the classical topology. Then any two maximal tori of $G$ are conjugate under $G$. Borel, *Linear algebraic groups* (1991), Corollary 11.3(1), p. 148.
- (B) `GroupScheme.QuasiSplitPinnedRealizationStatement` (module `Langlands.GroupScheme.Reductive.QuasiSplitPinnedRealizationStatement`), taken for fields in the universe `Type`. Let $k$ be a field with separable closure $E$, and let $d$, $d'$ be Galois pinning data of $G$, $G'$, where the Galois action on the root datum of $d$ preserves its base. Then every isomorphism $f$ of root data that carries base onto base and commutes with the Galois actions is induced by a $k$-isomorphism $e:G\to G'$. This $e$ restricts to a $k$-isomorphism $\tau$ of the pinned tori, and the cocharacter map of $\tau$ is the inverse of the coweight map of $f$. Conrad, *Reductive group schemes* (2014), Theorem 7.1.9(3), p. 245, and Proposition 7.2.11, p. 258.

Both (A) and (B) enter only as hypotheses of the implication. The modules that state them do not prove them.

## Mathematical origin

This is the argument sketched for `DualIsomorphismRealizationStatement` in Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), §§7.5–7.6, with its two structural inputs separated out. Let $H$, $H'$ be quasi-split over the number field $F$, with dual models $M$, $M'$ in the matrix L-groups $\mathcal G,\mathcal G'$, and let $(x,1)\mathcal G(x,1)^{-1}=\mathcal G'$.

1. Choose Galois pinning data of $H$ and $H'$ over $\bar F$ whose Galois actions preserve the bases (quasi-splitness). Let $T$, $T'$ be the pinned tori.
2. Conjugation by $x$ maps $\widehat H$ onto $\widehat H'$. It carries the embedded dual torus $M(\widehat T)$ to a maximal torus of $\widehat H'$. By (A), this torus is conjugate under $\widehat H'$ to $M'(\widehat T')$. This gives an isomorphism of cocharacter lattices of $T$ and $T'$.
3. Root and coroot data are read off from the embedded dual tori, so this isomorphism is an isomorphism of root data. Correct it by an element of the Weyl group of $T'$ (realized in $\widehat H'$) so that it maps base onto base. The Galois actions of $\mathcal G$ and $\mathcal G'$ then show that it commutes with the Galois actions on the based root data.
4. By (B), the corrected isomorphism is induced by an $F$-isomorphism $e:H\to H'$.
5. Let $S$ be any maximal $F$-torus of $H$. Over $\bar F$ it is conjugate to $T$, and $e(S)$ is conjugate to $T'$ in the same way. The comparison of geometric conjugation and dual conjugation in the dual models turns these conjugations into elements of $\widehat H$ and $\widehat H'$. These elements give the element $y\in\widehat H'$ required by `TorusRealization` for $S$.

The module states the implication and does not prove it.
