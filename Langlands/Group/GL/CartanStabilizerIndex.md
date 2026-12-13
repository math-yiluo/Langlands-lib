# Relative index of Cartan stabilizers

Write $H_f$ for `conjIntegral v ϖ f`, the subgroup of the integral group $K$ remaining integral under conjugation by $\operatorname{diag}(ϖ^{-f})$. Let $ϖ$ be a uniformizer, and let the residue field have finite cardinality $q$. For antitone $f,g$ such that every strict drop of $g$ is also a strict drop of $f$, `relIndex_add` proves

$$[H_f:H_{f+g}]=q^{\sum_{i<j}(g_i-g_j)}.$$

In particular `relIndex_succ_smul` gives $[H_f:H_{(n+1)f}]=q^{n\deg f}$. This calculation supplies the change of level needed to compare spherical Cartan sums in Kazhdan–Patterson, *Towards a generalized Shimura correspondence* (1986), Proposition 3.6.

For $a\in K$ the criterion `mem_conjIntegral_of_entries` gives the entry tests $v(a_{ij})\le v(ϖ)^{f_i-f_j}$. Thus enlarging the gaps decreases the subgroup. `conjReduction` conjugates an element of $H_f$ as above and reduces it to the residue field. Vanishing of a reduced entry means strict inequality in the corresponding test. By discreteness this is exactly the test with exponent increased by one.

At a strict cut of $f$ the lower left block automatically vanishes after reduction. Adding the fundamental coweight at that cut requires vanishing of the upper right block as well. Every shear occurs in the image by lifting with `IntegralReduction.lift`, which preserves zero entries, and conjugating back. The lift stays upper triangular, so the entry bounds hold for this reverse conjugation. `CartanBlock.index_eq` now gives the one-step index, with exponent the area of that block.

The induction follows the coweight descent of `CartanQuotient.CellCount.exists_descent` and `antitone_sub_coweight` in `CartanCellCountProof`. Subtracting the coweight from $g$ preserves antitonicity and introduces no new strict drops. `degree_add` and `degree_coweight` identify the decrease with the area just counted. Relative indices multiply in the resulting tower, and a constant $g$ gives identical stabilizers.
