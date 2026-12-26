# Comparison by single crossings

For the archimedean reduction of AGIKMS, Theorem 1.8.1 and §§2.1–2.3, consider compact labels of a pair $S$, a unitary irreducible coefficient $σ$ and an imaginary parameter $t$ on its split dual. The label $i$ gives a parabolic pair and a lift $a_i$ from $S$. The operator from $i$ to $j$ is `evaluate (D.family i j) t` for a `DirectionSystem` $D$. It uses the representative $w=a_j a_i^{-1}$ and has target written in the model of $j$.

## Labels in one chamber

`TranslatedCells i j a b` requires $a.\mathrm{long}=b.\mathrm{long}\, w$ and a measure-preserving measurable equivalence from the domain of $a$ to that of $b$ that fixes the underlying elements of the group. The cells use the same Whittaker subgroup.

For labels with the same positive directions, `cone_of_same` sends the translated positive cone at $i$ into the one at $j$ at the same depth. Indeed a positive root at $j$ pulls back to a root at $i$ and cannot become negative, since the reverse lift has empty inversion set. Trace duals transport by the split map. The operator `translation` acts by $F(g)\mapsto F(gw)$ and uses the coefficient of the target label. Its induction law follows by expressing any source parameter as $a_i t$ and using the ratio operator on the translated section.

`TranslatedCells.entire` pulls the entire Jacquet family at $j$ back to an entire family at $i$. In the chamber the measure equivalence and the representative relation identify the two integrals. The ratio lift belongs to the maximal compact subgroup, so translation preserves flat families and hence the required analyticity. `DirectionSystem.same_jacquet` applies uniqueness of the entire family and the translation formula for the normalized operator at the imaginary parameter.

## Gallery induction

Take an entire family $Ω_i$ at each label for a common Whittaker character and inducing form, with translated cells for labels in the same chamber. `DirectionSystem.Compares` with scalar $s$ means

$$
s\,Ω_j(a_jt)(T_{ij}(t)F)=Ω_i(a_it)(F)
$$

for every smooth section, with $T_{ij}$ the evaluated operator above. Given weights $r(α)$ on oriented directions, assume this comparison with scalar $r(α)$ for single crossings of $α$ between the special `chamber` labels with representative one. `DirectionSystem.gallery` proves it for any two labels with scalar the product of $r(α)$ over their crossings.

The proof uses `CompactLabel.induction`. Equal chambers contribute the empty product, and crossing one wall contributes just its weight. For a between triple, `DirectionSystem.comp` composes the operators and `Between.crossings_prod` splits the scalar. The intermediate evaluation cancels by applying the second comparison to the image of the first section and then applying the first comparison. There is no division by a Whittaker value. The single-crossing comparisons and existence of the specified integral and Jacquet systems remain hypotheses.
