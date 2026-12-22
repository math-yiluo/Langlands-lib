# Proper auxiliary expansions and extension sums

`LeviExtensionSumStatement` gives the passage from the smaller stable expansions on p. 132 to (10.8) on p. 134 of James Arthur, *A stable trace formula I. General expansions*. The same regrouping occurs on p. 139 with the stable elliptic product indices in place of the orbital indices. The statement applies on one fixed test.

The finite set of labels $E$ of the proper elliptic representatives at the given places carries the global factors $\iota_e$. For each $e$ the hypothesis on `gap` is the smaller stable expansion in the form

$$
 \mathrm{gap}_e=\sum_{R'} w_{e,R'} S_{R'}(e).
$$

In (10.6) this is the difference of the smaller stable trace and its orbital part on a matching test. The hypothesis uses the simplified formula for the smaller auxiliary group. Its use requires both the smaller stable expansion and vanishing away from the distinguished datum there. The multipliers $w_{e,R'}$ are the ratios of the corresponding Weyl orders.

`LeviExtensionSum` describes the other indexing by a proper Levi $R$ of the quasi-split form, an elliptic datum $d$ for $R$ and a contributing elliptic extension $t$. These labels run through finite families. The right labels include the extensions occurring on the left, with their multiplicities, after omitting the zero contributions from the complementary group labels and full Levis in Arthur's application of Lemma 10.2. Empty extension families are allowed. The stable indices $i$ can run through an infinite set. Write $b_{R,d}(i)$ for `coeff` and $U_{R,d,t}(i)$ for `value`, the smaller stable weighted value on the transferred test.

`PairClasses` requests the orbit identifications of `LeviRearrangement` and the identification of the individual weights, in the normalization of `LeviPairOrbit`. The transport condition is on one stable auxiliary sum at a time. There must be a common value on each orbit class giving $S_{R'}(e)$ on the left and $\sum_i b_{R,d}(i) U_{R,d,t}(i)$ on the right. This encodes transport of the stable sums and orbit invariance in Lemma 10.2. The geometric classification of the pairs and the weight identifications are inputs. The ordinary matrix realization of the three non-Weyl weights is treated by `OrdinaryLeviWeightsStatement`.

Put $B_{R,d}(i)=\sum_t \iota_{R,d,t} U_{R,d,t}(i)$. From finite support of each $b_{R,d} U_{R,d,t}$, the result gives finite support of $b_{R,d} B_{R,d}$ and

$$
 \sum_e \iota_e\mathrm{gap}_e
 =\sum_R w_R\sum_d \iota_{R,d}\sum_i b_{R,d}(i) B_{R,d}(i).
$$

Here $w_R$ is the ratio for $R$ in the quasi-split form. Vanishing for Levis without a global correspondent and the change of Weyl group are separate steps.
