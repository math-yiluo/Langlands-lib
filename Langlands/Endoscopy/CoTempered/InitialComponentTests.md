# A pair of assembled images for testing morphisms

`InitialComponentTestsStatement` concerns the full-group functor $A$ assembled from the signed terminal quotients in `RationalRankDecomposition`. This internal result supplies test objects for an adjunction argument in the Jacquet comparison. The motivation is the use of Aubert duality in AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2 and §7.3, printed pp. 122–129.

Take a group $G$ with a topology and a locally compact nonarchimedean subgroup $H$ with index-two data $D$. Let $E$ be a rational realization of $H$ over a nonarchimedean local field and $C$ terminal data for $D$ indexed by the roots of the chart of $E$. Fix a match $m$ between $E$ and the family of $C$, so $A$ is `m.assembled`.

For every finite-length smooth complex representation $X$ of $G$ there exist finite-length smooth complex representations $Y,Z$ of $G$ and full-group maps

$$ X \xrightarrow{a} AY \xrightarrow{b} X,\qquad
   X \xrightarrow{c} AZ \xrightarrow{d} X $$

such that $b\circ a+d\circ c=1_X$. Equivalently $X$ is a retract of $AY\oplus AZ$. The statement uses the four maps directly and allows mixed restriction ranks. It does not specify an inverse to $A$.
