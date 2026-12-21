# Characters on the double cover from χ-data

`Langlands.Endoscopy.Cover.AdmissibleCharacter` states the character construction and transformation rule of Kaletha, *On L-embeddings and double covers of tori over local fields* (2026), §3.2, Definition 3.2.1 and Fact 3.2.2, pp. 1240–1241, using the signed presentation of §3.1, Remark 3.1.3, p. 1238.

Let $D$ be a cover datum for $T$ with signed set $R$. Take one representative $a$ in each signed orbit $O$. A signed lift $(z,x)$ has $z\in\mu_2(\mathbb C)$ and coordinates $x_O\in F_a^\times$ over $t\in T(F)$, as in `DoubleCover`. The asymmetric coordinate equals $\bar a(t)$, and for a symmetric coordinate $x_O/\tau(x_O)=\bar a(t)$. `HasChiCharacter` specifies the value
$$
\theta_\chi([z,x])=z\prod_O\chi_a(x_O).
$$
Here $\theta_\chi$ belongs to `GenuineCharacter D.inl`, so it is a continuous homomorphism to $\mathbb C^\times$ restricting to the standard inclusion on the central signs. For ζ-data the restriction at symmetric indices to $F_{\pm a}^\times$ is trivial. `HasZetaCharacter` specifies the ordinary continuous character of $T(F)$ by $\zeta_T(t)=\prod_O\zeta_a(x_O)$.

`AdmissibleCharacterStatement` asserts `CharacterFormulas` for every torus and signed set split by a common finite Galois normed extension of a locally compact nontrivially normed field of characteristic zero. Each continuous family of the indicated kind gives a unique character with the displayed values. Two continuous sets of χ-data give continuous ζ-data $\chi'/\chi$. Conversely $\chi\zeta$ is continuous χ-data, with
$$
\theta_{\chi\zeta}(y)=\theta_\chi(y)\,\zeta_T(\operatorname{projection}(y)).
$$
All operations on families are pointwise, with the character and continuity requirements imposed only on the indicated field units. The assertion concerns the characters attached to these families. The parametrization of all genuine characters involves additional Weil group data.
