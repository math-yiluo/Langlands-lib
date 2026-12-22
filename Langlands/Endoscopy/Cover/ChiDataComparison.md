# Twisting the canonical embedding by χ-data

`ChiDataComparisonStatement` compares Kaletha, *On L-embeddings and double covers of tori over local fields*, §§3.2, 3.4 and 4.1, with Langlands–Shelstad, *On the definition of transfer factors*, §§2.5–2.6.3 (retained PDF pp. 16–20). It combines the character of Definition 3.2.1, the parameter of Definition 3.4.5 and the canonical map (4.1.1). The ordinary target is the case of trivial additional twist in Kaletha, *Covers of reductive groups and functoriality*, Construction 2.8.3.

Use the actual roots of a maximal torus $T$ over a finite Galois splitting field $K$ and the root datum of the inclusion. The local field has characteristic zero. The inputs are a pinned matrix realization as in `Langlands.Endoscopy.Cover.PinnedTitsProduct`, a continuous surjection $q$ from the Weil side onto $\operatorname{Gal}(K/F)$ and the stabilizer reciprocity properties `IsArtinFamily` of `Langlands.Endoscopy.Cover.ChiParameter`. The assertion applies to every `TitsSystem` realizing the root products. It includes existence of a base gauge and canonical map.

For any such canonical map $f$, `ChiComparisonLaw` asserts that choices of representatives exist and each set of continuous χ-data gives a unique genuine character $\theta_\chi$ with the signed-lift formula of `HasChiCharacter`. For each choice $A$ it requires a unique twist `IsChiTwist`. This is an injective continuous homomorphism $\xi$ from the ordinary torus L-group over the Weil group. Its parameter has left component $r_p^A$ given by `WeilChoice.chiParameter` in the base gauge $p$. For every correspondence satisfying `TitsSystem.IsCorrespondence`, that parameter represents the class of $\theta_\chi$. The comparison uses the full maps

$$
\xi(t,w)= f(t r_p^A(w),w)
        = (j(t)j(r_p^A(w)) n(\omega_T(q(w)))s(w),w).
$$

The first equality uses the isomorphism `ParameterTwist` from `Langlands.Endoscopy.Cover.CanonicalEmbedding`. The second expression has Weil matrix in the sense of `TransferFactor.IsChiEmbedding` in `Langlands.Endoscopy.TransferFactor.ChiEmbedding`, for the χ-data composed with reciprocity. Conversely, every matrix function satisfying that classical predicate is the Weil matrix of a twist for some choice $A$. The two directions use the matching of right transversals and equality of cochains in `RootChiParameterStatement`. Different choices for the same χ-data give conjugate maps by an element of $j(\widehat T)$.

## Changing the data

For $\chi'$ and $\chi$ with a common choice $A$, let $\zeta=\chi'/\chi$. In `ChiChange` the ratio is continuous ζ-data, $\delta$ is its ordinary character on $T(F)$, and $z$ is the ordinary cocycle given by the orbit product of Lemma 3.4.4. With $\pi$ the cover projection, the formulas are

$$
\theta_{\chi'}(y)=\theta_\chi(y)\,\delta(\pi(y)),\qquad
\xi_{\chi'}(t,w)=(j(z(w)),1)\,\xi_\chi(t,w).
$$

The second formula is LS §2.6.3. The two identities use the multiplicativity of the orbit products, with the common gauge correction canceling on the parameter side. Identification of $z$ with $\delta$ under the ordinary torus correspondence is conditional on `IsOrdinaryTorusLLC` and `IsInductionCompatible`. The normalized genuine correspondence is specified separately in `GenuineCorrespondenceStatement` following Theorem 3.4.3. The pointwise comparisons here require no choice of an ordinary correspondence.
