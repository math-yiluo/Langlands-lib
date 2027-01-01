# Degreewise comparison with regular Ext

`Langlands.Aubert.General.RationalPointFamily.RationalBBKStatement` states a
finite-length form of the comparison of Bernstein, Bezrukavnikov and Kazhdan,
*Deligne-Lusztig duality and wonderful compactification*,
`bbk-1701-07329-deligne-lusztig-duality`, PDF SHA-256
`b4d7e169c2116d536827229d92c72e10d16697edf3477358bef10b32267562c6`,
§1, pp. 1–2, defining display and footnote 1, Theorem 1.1.

Let $G$ be connected reductive over a nonarchimedean local field $k$.
Choose a maximal split torus, a generic cocharacter and any linear order
on the associated simple relative roots. Let $Q$ be the full subcategory of
finite-length smooth complex representations of $G(k)$. Write $z$ for
`GroupScheme.rationalCharacterRank G`. The [relative rank identity](../../../GroupScheme/Rational/RelativeRankIdentityProof.md)
identifies this with the rank of a split component of the centre.

For $X\in Q$ the statement requires both

$$
 \operatorname{Ext}^{n}_{\mathrm{reg}}(X)=0\quad (0\le n<z),\qquad
 \operatorname{Ext}^{z+q}_{\mathrm{reg}}(X)\cong H^q(DL(X^\vee))\quad(q\ge0).
$$

For each $q$ the isomorphism is natural on $Q^{\mathrm{op}}$, with values in
the ambient smooth representation category. [Regular Ext](../../Homological/RegularExt.md)
derives smooth Hom into the left regular representation in the ambient
category, retaining the commuting action by $h(y)\mapsto h(yg)$. Arrows act
by precomposition. On the other side smooth contragredience reverses arrows
and [Deligne–Lusztig cohomology](RationalDeligneLusztig.md) preserves them.
The latter uses normalized functors, the signs from the chosen order and
one cochain degree per removed root.

Theorem 1.1 compares $DL(\check M)$ with $R\operatorname{Hom}_H(M,H)[z]$
for complexes with admissible cohomology. Here $M=X[0]$. Taking degree $q$
of a shifted cochain complex reads degree $q+z$ before shifting. Thus the
inverse comparison gives the displayed orientation, and the negative
degrees of $DL$ give the first vanishing assertion. This formulation asks
for the comparison on all the indicated local fields, including equal
characteristic, using the explicit smooth functors above. It makes no
assumption of Ext concentration or of a duality on support categories.
It states the comparison degree by degree and supplies no proof of it.
