# Transfer at minus one for a unitary Levi

Let $D/F$ be quadratic in a fixed algebraic closure of the p-adic field $F$. Write $H$ for the subgroup $W_D$ inside $W_F$. The function `UnitaryBlocks.inside` identifies an element of $W_F$ belonging to $H$ with its value in the common-closure Weil group of $D$.

Take a normalized family of reciprocity maps, an element $x$ of $W_F$ mapping to $-1$, and any $s$ outside $H$. The proposition `UnitaryArtinTransferStatement` asserts two formulas for the reciprocity map of $D$.

* If $x$ belongs to $H$, then $x(sxs^{-1})$ maps to $-1$.
* Otherwise $x^2$ maps to $-1$.

The membership proofs in the formulas are explicit arguments. Normality and index two give the indicated memberships. The proposition also gives a reciprocity candidate over any p-adic field $E$ identified with $D$ by a $\mathbb Q_p$-algebra isomorphism. The inverse of `intermediateWeilOf` carries every element mapping to $-1$ to an element mapping to $-1$ under this candidate.

This is an auxiliary calculation for the unitary case of the lift comparison in AGIKMS, Appendix A.6, Lemma A.6.1. The two products are representatives of transfer in an index two subgroup. The transfer relation in `NormalizedReciprocity` identifies their image with the inclusion of the base field unit. It is this unit that occurs in the general linear central character formula for the inducing factors. The statement concerns the value at minus one and makes no assertion of geometric normalization for the transported candidate.
