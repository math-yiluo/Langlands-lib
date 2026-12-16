# Induction on highest derivative multiplicity

This calculation follows the same-type argument of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Lemma C.3.1, Proposition C.4.1 and Corollary C.4.2](https://arxiv.org/abs/2410.13504v3). It derives the scalar-one result from explicit stable and endoscopic comparisons and the two base cases.

## Inputs

A `ScalarDatum` has two packets, the formal derivative on source labels, a set `copies` of selected source occurrences and a scalar. Its order $k$ is the size of that set. It assumes `StableDerivative`, a multiplicity-free target with a chosen member, scalar one at order zero and scalar in $\{1,-1\}$ at order one. The last input corresponds to the restriction of the twisted derivative to the general linear group.

`SplitComparison` uses an occurrence vector $x$ and a target vector $y$. The orders of the two factor data are the counts of selected indices with $x_j\ne0$ and $x_j=0$. The weighted identity at $x,y$ on supported tests has the product of the factor scalars on its right. The factor data are inputs. Only these counts and the comparison are required of them. The construction of the actual endoscopic factors, the identification of `copies` and transfer remain separate.

`ScalarDatum.Recursion` requires a family of such data. At orders greater than one it assumes target character independence, the test splitting and target twist action for even orthogonal groups, and a split comparison inside the family at one generator belonging to `copies`.

## Proof

`exists_supported_ne_zero` first detects a target packet on an allowed test. If all those evaluations vanished, splitting an arbitrary test and using determinant cancellation on the other component would give vanishing everywhere. Independence would then force the weighted target vector to vanish, contradicting its coefficient at the chosen member.

`Recursion.one` proceeds by strong induction on $k$. At order one the dichotomy from `StableDerivative.scalar` excludes $-1$. For $k>1$ the generator selects exactly one copy and its complement has size $k-1$. Both factor scalars are one by the base case and induction. Thus the weighted derivative is nonzero on a supported test. If the stable scalar were zero, effectiveness would force all individual derivatives to vanish, a contradiction.

`Recursion.supported` eliminates both scalars in a comparison supplied at every vector with factors in the family. `supported_of_small` needs only the two base cases for the factors if the original set has size at most one. Neither conclusion needs equality on tests outside the prescribed component.
