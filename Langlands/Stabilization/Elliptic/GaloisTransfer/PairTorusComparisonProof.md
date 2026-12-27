# Comparing the dual tori in the endoscopic group

`pairTorusComparison` proves `PairTorusComparisonStatement`. Let $j_a$ and $j_b$ denote the ambient and endoscopic embeddings of complex dual tori.

First restrict the centralizer calculation for $j_a$ to $\widehat H$. Its image lies in $\widehat H$ and is already its own centralizer in $\widehat G$, so it is its own centralizer in $\widehat H$. Both dual embeddings now have the requisite diagonalizations and centralizers in the same connected algebraic matrix group. `DualRealization.exists_latticeEquiv_of_conj_groups` applied with identity ambient conjugator and `StandardModel.matrixMaximalTorusConjugacy` gives $x\in\widehat H$ and a cocharacter lattice isomorphism. The tori are split over $K=\overline F$, so `DualRealization.exists_iso_of_cocharacterEquiv` realizes this isomorphism by $f:T_{b,K}\to T_{a,K}$. Evaluating on cocharacters gives

$$x j_b(\widehat f(z))x^{-1}=j_a(z).$$

For $\sigma\in\operatorname{Gal}(K/F)$ take the specified lift $(g,\sigma)$ for $a$ and a lift $(k,\sigma)$ for $b$ from `GaloisEllipticTriple.exists_lift_embed`. Their membership in the same extension puts $y=gxk^{-1}$ in $\widehat H$. The formula `dualPullback_galoisConj` and the two lift actions give the same displayed identity for $e=\sigma(f)$ and $y$.

Apply the latter identity to $\widehat{e^{-1}}(z)$ for a dual point $z$ of $T_b$. After cancellation, the two identities show that $x^{-1}y$ conjugates $j_b(z)$ to $j_b(\widehat{e^{-1}\circ f}(z))$. Since $x^{-1}y\in\widehat H$, the endoscopic dual model's comparison property realizes $e^{-1}\circ f$ by conjugation in $H(K)$.
