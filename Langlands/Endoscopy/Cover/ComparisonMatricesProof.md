# The parameter of the section ratio

`comparisonMatrices` proves `ComparisonMatricesStatement`, the calculation
leading to (4.5.1) on pp. 66–68 of Kaletha, *Covers of reductive groups and
functoriality* (`kaletha-covers-2209-14357-v2`). The proof uses only the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Existence of coordinates

The private lemma `coordinates_of_embedding` unpacks an `IsChiEmbedding`.
It keeps the embedding's single system of coset representatives
$(\Lambda, S, v_0, v_1)$ and its χ-datum, and chooses (by `choose`) the
Weyl element $\omega(w)$ and the Tits representative $m(w)$ as functions of
the Weil element $w$. The cochain $r$ is the `chiCochain` of that system.
This gives `ChiCoordinates` without any canonical choice of
representatives. Applied to the two embeddings it gives the first two
conjuncts.

## The section ratio

Fix any coordinates $(r_G, m_G)$ and $(r_H, m_H)$ and any correcting
cochain $r_1$. At each Weil element substitute the two matrix formulas
$c_G=j(r_G)m_Gs_0$ and $c_H=j(r_H)m_Hs_H$ (the last conjunct of
`ChiCoordinates`) into $c_H=j(c)c_G$. With $g=m_Gs_0$ this gives
$$
 j(r_H)m_Hs_H=j(c)j(r_G)g.
$$
The private lemma `section_ratio`, for a homomorphism $j$ from a
commutative group, multiplies on the left by $j(r_H)^{-1}$, includes the
correction $j(r_1)$ on the left and cancels $g$ on the right:
$$
 h g^{-1} = j(r_1)m_Hs_Hg^{-1} = j\big((r_G/r_H)\,c\,r_1\big).
$$
The only factors reordered in this calculation lie in the commutative dual
torus. Injectivity of $j$, from the dual splitting of the ambient group
(`IsDualSplitting.injective`), and `Function.leftInverse_invFun` identify
`sectionParameter j h g` with $(r_G/r_H)c\,r_1$; this is the second
clause. Substituting it and multiplying by $g$ gives the first clause,
$h = j(\text{sectionParameter}\ j\ h\ g)\,g$.

For the third clause, rewrite $j(\text{sectionParameter}\ j\ h\ g)$ as
$hg^{-1} = j(r_1)m_Hs_Hg^{-1}$ and move $j(r_1)$ past $m_H$ using the
commutation hypothesis $m_Hj(r_1)=j(r_1)m_H$, which gives
$m_H(j(r_1)s_H)g^{-1}$.
