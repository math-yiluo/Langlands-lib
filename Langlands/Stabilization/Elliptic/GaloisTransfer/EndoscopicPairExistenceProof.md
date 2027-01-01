# Existence of a triple and endoscopic class in Kottwitz's Lemma 9.7

`endoscopicPairExistence` proves `EndoscopicPairExistenceStatement`, the existence assertion for strongly regular elliptic pairs in R. Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Lemma 9.7, p. 396. Write $K=\overline F$. Let $r$ be the rational representative chosen for the given stable class, $T$ its centralizer torus, $t$ its point and $\kappa$ the second coordinate of the pair.

## Constructing the triple

The dual model's centre criterion `dualModelCentre` identifies dual points trivial on the simply connected preimage torus with points mapping into the dual centre. Apply `pairDatum` to the elliptic torus and $\kappa$. This gives an elliptic Galois datum and a lift $u\in\widehat T$ of $\kappa$ with $s=j_T(u)$, where $j_T$ is the ambient dual embedding. The dual group of the datum contains $j_T(\widehat T)$, and the extension has individual Galois lifts acting as prescribed on this embedded torus. By `galoisEllipticTriple` there is a triple $A$ with precisely this datum. Write $H$ for its quasi-split group.

## Realizing the torus over the ground field

Choose Galois pinning data of $H$ with maximal torus $B$ and inclusion $j_B:B\to H$. By `pairTorusComparison` we get $f:B_K\to T_K$ admissible via $x\in\widehat H$. For every $\sigma$, the automorphism $\sigma(f)^{-1}\circ f$ of $B_K$ is induced by conjugation in $H(K)$. Apply `pairTorusDescent` to $f^{-1}$. It gives $i:T\to H$ over $F$ with

$$i_K=\operatorname{Int}(g)\circ j_{B,K}\circ f^{-1}$$

for some $g\in H(K)$. This is a maximal torus inclusion over $K$. Closedness descends by faithful flatness for affine schemes and maximality follows by reflection under field extension.

The displayed equation makes $f$ a conjugation comparison in $H$ between the pinned torus and the new torus. The dual model of $H$ therefore gives $y\in\widehat H$ conjugating the new dual embedding to the pinned embedding composed with $\widehat f$. Thus the identity identification of the new torus with $T$ is admissible via $xy\in\widehat H$.

## Transferring the point and its class

Conjugation by $xy$ gives an injective matrix homomorphism taking $\widehat H$ into $\widehat G$ and matching the dual embeddings. Apply `pairEllipticity` with the rational identity isomorphism and `pairRegularity` with the geometric identity and `strongRegularity`. The new torus is elliptic and after base change it represents the full centralizer of $i(t)$. The point centralizer is closed representable because $H$ is separated. Naturality of base change for sections and fpqc reflection of equality of representable subgroup functors identify it with the image of $i$ over $F$ as well.

This gives a strongly regular elliptic representative $q$ of $H$. For its stable class $z$, `strongRepresentativeDescent` compares the chosen representative of $z$ to $q$. It gives a rational isomorphism of their tori carrying the chosen point to $t$ and induced geometrically by conjugation. If $v\in\widehat H$ is the dual comparison, the resulting identification with $T$ is admissible via $w=xyv^{-1}\in\widehat H$.

The geometric image of the chosen point has the required centralizer by naturality and the base change of the centralizer identity for $r$. This proves `HasStrongImage`. Finally $w$ commutes with $s$, so $w s w^{-1}=j_T(u)$, and restricting $u$ to the simply connected preimage yields $\kappa$. These are the remaining conditions of `ComesFrom`. The proof uses the connected reductivity implied by quasi-splitness and does not require the additional simply connected derived-group hypothesis of the statement.
