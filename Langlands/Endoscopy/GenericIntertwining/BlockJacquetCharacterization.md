# Characterizing a permutation operator by Jacquet evaluation

Consider irreducible tempered blocks over a $p$-adic field, a permutation $w$, and a nonzero Whittaker functional on the inducing tensor. Use Jacquet families for this functional and for its transport by inverse tensor reindexing, with the same self-dual measure. `jacquetAtZero` composes the value at zero with the isomorphism from native induced vectors to sections. Write $\ell$ and $\ell'$ for the two resulting functionals.

For a $G$-intertwiner $A$ from the original induction to the permuted induction at zero, `Operators.jacquet_iff` and `jacquet_single_iff` characterize the corrected value $J_w$ of `BlockJacquetCocycle` by

$$
 A=J_w\quad\Longleftrightarrow\quad \ell'\circ A=\ell
 \quad\Longleftrightarrow\quad \ell'(Ax)=\ell(x)
$$

for any fixed $x$ with $\ell(x)\ne0$. `exists_unique_jacquet` supplies existence and uniqueness without a given operator presentation. `normalized_preserves_iff` says the original normalized value satisfies the equation exactly when the inversion product of shifted ratios equals one.

`UnitCellTest` is a section $x$ with compactly supported scalar Jacquet restriction and $\ell(x)=1$. `unitCellTest_exists` takes a compact test from `BlockTemperedTests` and rescales by the inverse of its nonzero Jacquet evaluation. This uses only the source data. `unit_test_iff` shows that for every permutation and corresponding target family, $\ell'(Ax)=1$ is equivalent to the full functional equation.

`stable_characterization` and `twisted_characterization` identify the literal functional equation with `IsNormalizedValue` for any proposed intertwiner under the respective matching assumptions. The first matches the original block $i$ with block $w(i)$. The second matches it with the pullback of the block at the reversed index of $w(i)$ by the pinned twist for a continuous involution. The target throughout is the permuted standard model.

## Proof

Bernstein's irreducibility theorem for unitary products applies because tempered blocks are unitarizable and twisting at zero leaves their actions unchanged. The target Jacquet functional is nonzero by surjectivity of the model isomorphism and nonvanishing of the Jacquet family. A difference of intertwiners that is killed by this functional cannot be surjective, so irreducibility makes it zero. Apply this to the corrected value, which satisfies the equation by `jacquetValue_preserves`.

For the single evaluation, use induction admissibility and Schur's lemma on the source after composing $A$ with the inverse of $J_w$. Its scalar is fixed by the evaluation at $x$. For the criterion on the uncorrected value, a nonzero corrected map cannot be fixed by multiplication by a scalar other than one. In the matched cases apply the inversion cancellations in `BlockJacquetCocycle` and uniqueness of normalized values.

## Origin

AGIKMS v3 (arXiv:2410.13504), §1.7, pp. 24–25, Theorem 1.8.1, p. 27, and §§2.1–2.4 supply the normalization problem and the GL comparison. The converse and the single-vector criterion are derived here using the Library's `bernsteinUnitaryProductIrreducibility`, `induced_isAdmissible` and `admissibleSchur_scalarEndomorphism`. No classical coefficient hypothesis (S1′) or (S2′) enters this GL argument.
