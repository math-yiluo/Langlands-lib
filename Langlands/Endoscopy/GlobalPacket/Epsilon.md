# Root numbers and the component character

## Formula and scope

Arthur §1.5 pp. 46–47 (1.5.6)–(1.5.7) and Mok §2.5 p. 34 (2.5.3)–(2.5.6) define the character using the adjoint representation. They take the determinant factors on the component group from symplectic summands with central epsilon factor $-1$. Here we use the **block formula** recalled in AGIKMS Appendix F p. 220, in the proof of Propositions F.8.2(2) and F.8.4(2). For [discrete blocks](Blocks.md) $\tau_i[d_i]$ it reads

$$r_{ij}=\prod_{w\text{ of } E}\epsilon(1/2,\tau_{i,w}\times\tau_{j,w},\psi_{E,w}),\qquad
\epsilon(e_i)=\prod_{j\ne i}r_{ij}^{\min(d_i,d_j)}.$$

We use the pair in the order printed there, with **both** representations changed in the dual formula. The field $E$ here is the field of the cuspidal GL representations, the base field for the orthogonal and symplectic groups. Each split pair of places contributes both factors. The generators in the formula are in the common sign presentation. In a determinant kernel an individual generator need not exist. Use the product formula on representatives there.

This is a conditional construction from local scalars. It does not identify the block formula with the adjoint decomposition in Lean or prove the analytic inputs to the formula. `PairFactors.value` is indexed by actual places and pairs of fixed cuspidal classes. It does not see the Arthur lengths. In particular two distinct blocks with the same cuspidal class still require the pair factor. `finite` concerns distinct **indices**, and `root_prod` exhibits the product on their finite support. The diagonal $i=j$ is never used in a row.

## GL inputs for application

| Input to supply or prove | Role |
| --- | --- |
| Localize every unitary cuspidal class on its actual field, including the archimedean components. Identify the local GL correspondence and rank with those used in the parameter localization. | Fixes the arguments of `value`. |
| Fix a nontrivial additive character of $\mathbb A_F/F$, composed with the trace for $E/F$. Use its local components and the self-dual measures. At finite places use the normalized Rankin–Selberg factor $c q^{-ms}$ at $s=1/2$, including the conductor exponent. At infinity use the matching local Langlands epsilon factor at the same point. Establish existence, uniqueness and compatibility with these same data. | Identifies the scalars as local pair factors. In the finite-place Library interfaces see `IsAutomorphicPairEpsilonFactor` in [FullFactorCompatibility](../../Correspondence/FullFactorCompatibility.md) and `IsArithmeticPairEpsilonFactor` in [ArithmeticFactors](../../Correspondence/ArithmeticFactors.md). |
| Prove simultaneous unramifiedness with conductor-zero additive datum outside a finite set, and value one there. | Supplies `finite`. |
| Prove interchange of the two GL factors, and prove that the global central product is unchanged by simultaneous duality for these fixed classes. For the latter, use the conjugation permutation on places and equivariance with the traced character. | Gives symmetry and the place identity in `signs_of_dual`. |
| Prove the central functional equation $r_{ij}r_{i^\vee j^\vee}=1$ for the globally normalized products, with the additive-character change accounted for by the product formula. | Together with place transport gives square one, and separately gives the comparison across dual data. No assertion that each local factor squares to one is needed. |

These hypotheses concern the GL root numbers. Identifying the relevant group image, the adjoint character and the local packet normalizations requires separate input. The transfer-factor epsilon constant does not enter `value`.

## Descent and comparison

`Signs` needs only symmetry and square one on the off-diagonal global products. `signs_of_dual` reindexes the product of supplied dual factors by the place permutation and substitutes it in the functional equation. This proves the square condition under the more detailed inputs above.

Encode a negative $r_{ij}$ by one in $\mathbf F_2$, setting diagonal entries to zero. `weight` multiplies this bit by the minimum length, `row` sums over $j$, and `form` pairs the resulting vector with the sign vector $x$. At the all-ones vector the double sum is zero by the involution $(i,j)\mapsto(j,i)$, since opposite entries agree and fixed entries vanish. Global isomorphism relations are trivial. Thus `descends` gives a quotient linear form and `epsilon` composes it with the nontrivial character of $\mathbf F_2$. `epsilonSp` and `epsilonEven` pull it back by the corresponding maps of quotients.

`weight_sign` uses square one to recover the complex value of each weighted sign. Multiplicativity on finite sums then gives `row_sign`, `epsilon_gen` and `epsilon_formula`. The last formula multiplies precisely the rows with $x_i\ne0$. For `Signs.compare` the central functional equation and square one give equality of matched pair factors. Reindexing both sums proves equality on matched representatives, including representatives in either determinant kernel. The argument works for any matching satisfying the specified identities and does not construct a contragredient class.
