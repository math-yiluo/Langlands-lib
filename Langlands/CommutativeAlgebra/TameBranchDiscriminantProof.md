# Discriminant order of a tame branch

`tameBranchDiscriminant` computes the contribution of one field factor in the discriminant formula of Ngô, §3.6, pp. 45–46. Write $A=k[[t]]$, $L/k((t))$ for the finite separable extension of degree $n$, and $B$ for its ring of integers.

The henselian integral closure theorem gives a DVR $B$ with fraction field $L$. Its residue field has degree one over the algebraically closed residue field of $A$. Thus the sum of ramification indices times residue degrees has a single term, and the ramification index equals $n$. Since $n<p$, its image in the residue field is nonzero.

`TameDifferent.count_normalizedFactors_differentIdeal_of_isSeparable` now gives multiplicity $n-1$ for the maximal ideal of $B$ in the different. The different is nonzero, so writing it as a power of that maximal ideal identifies it with the $(n-1)$st power. `Langlands.LocalField.dvrDiscriminantDifferent` then gives the discriminant ideal in $A$ as $(t)^{n-1}$, using residue degree one. Equality of principal ideals makes the basis discriminant associated to $t^{n-1}$, hence of order $n-1$.
