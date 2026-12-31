# The derivative relation from projected Jacquet counts

Fix the segment model $Y=D.\mathrm{seg}(\rho,d)$ of rank $n=D.\mathrm{rank}(\rho)$ and write $F=\mathrm{jac}(\rho,d)$ for the operator of a family satisfying `D.Actual`. For a table label $q$, let $[q]$ denote its basis vector. Under the hypotheses of [StarTableCommutationStatement](StarTableCommutation.md), `starTableCommutation` constructs a single normalized induction operator $I$ with `D.ActualInduction ρ d I` and proves both clauses of [CuspidalDerivative](../Packet/CuspidalDerivative.md).

$$
 F(Iv)=I(Fv)+v,\qquad
 F[p]\ne 0\ \Longrightarrow\ \exists q,\quad [q]\le F[p]\ \text{ and }\ [p]\le I[q].
$$

## The operator and lifting

The [tower](StarJacquetAction.md) and the finite composition series of induction in `D.FiniteInduction ρ d` give $I$ by [starTableInduction](StarTableInductionProof.md). Its basis entries count the irreducible models in normalized inductions by $Y$. Both $I$ and $F$ have zero entries for absent parabolics.

For lifting, $n>0$ and $Y$ is irreducible and supercuspidal. Every selected Levi of this rank satisfies `LiftConditions`, giving unimodularity of the unipotent radical and admissibility of the normalized Jacquet modules of the irreducible models. With the given local field structure and both actual count laws, [starTableLift](StarTableLiftProof.md) applies to this very $I$. It chooses a Jacquet quotient with GL factor $Y$ and uses normalized Frobenius reciprocity to obtain a positive induction entry. The quotient's residual label witnesses both inequalities.

## Two counts of one multiplicity

For commutation, `basis` fixes $q=(H',\tau)$ and compares coefficients at $p=(H',\sigma)$. The hypothesis `D.ProjectedCount ρ d` supplies a selected Levi $L$ of rank $n$ in an upper group $H$ over $H'$, with radical a limit of compact subgroups and admissible induction $A=Y\rtimes\tau$. Write $J_L$ for normalized Jacquet restriction. The two counts concern the multiplicity of $Y\boxtimes\sigma$ in $J_L A$, using the chosen Levi identification and the table models throughout.

* **Decompose the induction first.** In `projected`, restrict $I[q]$ to the labels of $H$ using `Finsupp.lcomapDomain` along `tableFiber B H`. These entries are the Jordan–Hölder counts of $A$. The restriction preserves the coefficient at $p$ after applying $F$ (`restrict`). Indeed a column contributing to that coefficient must come from a group with a selected Levi of GL rank $n$ over $H'$. By `StarTableInduction.upper` its family and standard degree $\deg(H')+2n$ force that group to be $H$. The finite series gives finite length of $A$, and [`jacquetFunctor_preservesShortExact`](../../Representation/Aubert/General/AlternatingOperator.md) uses the radical hypothesis. Thus [starExactCounts](StarExactCountsProof.md) computes the desired multiplicity as
  $$
    \sum_{\pi\in\mathrm{Irr}(H)} (I[q])(H,\pi)\,(F[(H,\pi)])(p)=(F(I[q]))(p).
  $$
  The sum uses the finite support of the restricted column. `D.Actual` identifies the weight at each such $\pi$ with the required Jacquet multiplicity.
* **Apply the projected formula.** Substitute $f=F[q]$ and $w(x)=(I[x])(p)$ into the formula in `ProjectedCount`. Actual Jacquet counts supply all entries of $f$, and actual induction counts supply the weights on its support. By `entry` the resulting multiplicity is
  $$
    \sum_{x\in\operatorname{supp}(f)} f(x)w(x)+\mathbf 1_{\tau=\sigma}
       =(I(F[q]))(p)+\mathbf 1_{q=p}.
  $$

[Jordan–Hölder independence](../../Representation/Filtration/MultiplicityIndependenceProof.md) (`HasJordanHolderMultiplicity.unique`) equates these two numbers.

## Other groups and linearity

If $p$ belongs to a different group, a nonzero coefficient of either composite would give a nonzero summand in its column expansion (`route`). Both entries at the intermediate label would be nonzero, hence both selected Levis would exist (`up` and `down`). For $FI$ the two Levis have the same upper group and GL rank, so `Tower.unique` identifies the residual groups of $p$ and $q$. For $IF$ they have the same residual group and GL rank, so `StarTableInduction.upper` identifies the upper groups of $p$ and $q$. Both are contradictions. The singleton $[q]$ also vanishes at $p$. This proves the identity on every basis vector. `Finsupp.lhom_ext'` and `LinearMap.ext_ring` extend it to endomorphisms over $\mathbb N$, which are then evaluated at $v$.

## Relation to Appendix C

The one-step operators follow Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §C.1 and Definition C.2.1, pp. 165–167. Compare the quotient and reciprocity argument in Lemma C.2.2, p. 168 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The coefficient one in `ProjectedCount` models the projection of Tadić's formula (Theorem C.1.1) when the inducing cuspidal differs from its conjugate dual. The Lean theorem assumes the projected formula explicitly. It requires no separate conjugate-duality test and makes no claim that this coefficient applies at a self-dual twist.
