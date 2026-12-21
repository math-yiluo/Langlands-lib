# Genuine characters and parameters

`Langlands.Endoscopy.Cover.GenuineCorrespondence` states Kaletha, *On L-embeddings and double covers of tori over local fields* (2026), §3.4, Theorem 3.4.3 (p. 1244), with Lemma 3.4.4, Definition 3.4.5 and the normalization in the proof of the theorem (pp. 1244–1246). The parameters are those of Definition 3.4.1 and Remark 3.4.2 (p. 1243). The torus $T$ and signed set are split over a common finite Galois normed extension $K/F$ of a locally compact nontrivially normed field of characteristic zero.

## Ordinary inputs

`GenuineCorrespondenceStatement` asserts the existence of continuous χ-data before imposing the following hypotheses on the Weil group and the ordinary correspondence.

* The group $W$ has a continuous surjection $q$ onto $\operatorname{Gal}(K/F)$. The reciprocity input `IsArtinFamily` of `ChiParameter` uses maps from the index stabilizers $W_a$ to $F_a^\times$.
* `IsOrdinaryTorusLLC` of `Cover.Torus` takes a homomorphism $L$ from ordinary continuous cocycles to ordinary continuous characters of $T(F)$. It is surjective with equality exactly modulo principal cocycles, and bounded parameters correspond to unitary characters.
* `IsInductionCompatible` makes explicit the ordinary normalization by local reciprocity, Shapiro induction and pullback for the split and norm-one factors in the proof of Lemma 3.4.4 (pp. 1244–1245). For one index $a$, `IsPairParameter` is a continuous one-cocycle $c$ of $W_{\pm a}$ in $\mathbb C^\times$ with the sign action. On $W_a$ it agrees via reciprocity with a continuous character $f$ of $F_a^\times$. For a symmetric index $f$ must be trivial on $F_{\pm a}^\times$. For any right transversal $S$ of $W_{\pm a}$, the ordinary cocycle with values
$$
 z(w)=\prod_{t\in S}c(u_t(w))^{t^{-1}\bar a},\qquad tw=u_t(w)t',\quad t'\in S,
$$
must exist and satisfy $(Lz)(t_0)=f(x)$ for $x$ mapping to $\bar a(t_0)$ by `orbitMap`. Here the map is $x\mapsto x/\tau(x)$ for a symmetric index and the identity otherwise. This premise concerns ordinary one-dimensional parameters and characters, with no cover in its definition.

## Assertions on the double cover

`ZetaCompatibility` identifies the ordinary cocycle of the full ζ-data product in `ChiParameter` with the character specified by `HasZetaCharacter`. For each Tits system $P$, `TitsSystem.IsCorrespondence` describes the unique family of bijections
$$
 E_p:\{\text{continuous genuine characters of }T(F)_R\}
 \longrightarrow \{W\to{}^LT_R^{(p)}\text{ continuous over }q\}/\widehat T.
$$
The target uses continuous homomorphisms modulo conjugation by the dual torus. The genuine character of any continuous χ-data has parameter represented by the cochain of Definition 3.4.5 for every choice of representatives. Multiplying a genuine character by the pullback of $Lz$ multiplies its parameter coordinate by $z$. The product of two genuine characters descends to an ordinary character whose parameter is the product of the two coordinates. Finally the transitions of `TitsSystem` carry the parameter of a fixed genuine character from one gauge to another. Uniqueness expresses independence of the auxiliary χ-data via the first normalization and the ordinary twisting rule.
