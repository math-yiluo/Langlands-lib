# Recovering the intertwining action from the packet identity

In `Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators`, `finiteActionOrder` and `actsOfALIR` prove [the two statements](ActsOfALIRStatement.md) drawn from the proof of AGIKMS Lemma 1.10.2, pp. 31–32. They use the same normalized induction and self-map as [the distributional comparison](LocalIntertwiningProof.md).

## Finite order and multiplicity one

If $z$ maps to $h$ in the finite group and $T_{z,c}=A_c(h)$, take $n=\operatorname{ord}(h)>0$. The homomorphism law gives $T_{z,c}^n=A_c(h^n)=1$. This proves `finiteActionOrder` for groups in any universe. The construction of $A_c$ is a separate input. The rest of the proof only needs such a positive power for each $z,c$.

Choose a splitting from `Realizes`. Write $i_j,p_j$ for its inclusions and projections in one induction. For an intertwiner $\iota$ from the model of the $j$-th constituent, $p_k\iota$ vanishes for $k\ne j$. Indeed a nonzero map between irreducibles would be an equivalence, contradicting injectivity of the summand labels. For $k=j$, `admissibleSchur_scalarEndomorphism` gives $p_j\iota=b\,\mathrm{id}$. The resolution of the identity now yields $\iota=b i_j$. This is `Summands.eq_smul_inc`.

Apply this to $T_{z,c}i_j$ to obtain $T_{z,c}i_j=d_j i_j$. The source is nonzero by irreducibility and $i_j$ is injective by retraction. Applying the $n$-th power to a nonzero vector in the image gives $d_j^n=1$, hence $|d_j|=1$. Since every $\iota$ is a multiple of $i_j$, the same scalar works for every $\iota$. This proves `Summands.exists_unit_scalar`.

## From traces to individual signs

Fix $z$. Choose $d$ once per residual **class** and marked summand. Extend by zero off the support to use `InductionData.weight`. Only values on the support enter the sums, so all occurrence weights have modulus one. With $s$ ranging over the target support, `traceSum_scalarExpansion` gives

$$R.\mathrm{traceSum}(p,z)=\sum_s m(s)\, (N.\mathrm{scalar}\ d)(s)\,\Theta_s.$$

First apply [Summands.trace_scalar](SummandTrace.md) to the self-map and the integrated action of each full test for the Haar measure of `B.group x`. This is done once per residual occurrence, including repetitions. The dependent sum runs over `N.Occ`. Then [scalarExpansion](../Packet/ScalarExpansionProof.md) groups by target class. The common normalization has already been removed by `localIntertwining`, so the factor in `ScalarComparison.expansion` is one.

By ECR2 and `ALIR`, `localIntertwining` identifies the trace sum with the packet expansion at the unshifted component of $z$. Restrict `Independent` to the target support. In `sign_eq_weight`, [counting](../Packet/InductionCountingProof.md) gives equal fibre sizes and shows that the weight at each induced occurrence is `N.scalar d` evaluated at its class. Express the grouped sum in that occurrence form and apply [scalarComparison](../ScalarComparisonProof.md) with the signs from `Paired`. It gives equality for each target occurrence, even when its class occurs several times. Finally `N.preserves` identifies the class at `N.matchOcc j` with `N.constituent j`, so the sign there equals the weight acting on every intertwiner at $j$. This proves `Acts` for the given correspondence.
