# Recovering cuspidal data from imaginary parameters

For a parabolic pair $P$ and a complex exponent $\nu$, `ParabolicPair.imaginaryDeformation`
is the imaginary exponent $i(\operatorname{Im}\nu+t\operatorname{Re}\nu)$ for a natural number $t$.
This auxiliary family allows the conjugacy problem for complex cuspidal data to be
reduced to the one for imaginary exponents.

`isKConjugateCuspidalData_of_imaginaryDeformation` assumes compact conjugacy for each
$t$, allowing a different conjugator each time. It gives compact conjugacy of the
original data in the sense of `IsKConjugateCuspidalData`, which permits different
nilradicals.

The proof adapts the characteristic polynomial argument of
`LeviClassRepresentativesProof` to split parts. The unital real algebra generated
by the target split part is commutative and fixed pointwise by the involution.
It is reduced because a nonzero nilpotent $x$ would give a nilpotent $x^\dagger x$
with positive regular trace. Fix a real basis of the source split part. Every image
of each basis vector under a conjugator lies in that reduced algebra and satisfies
the characteristic polynomial of left multiplication by the original vector.
By `finite_aeval_eq_zero_of_isReduced` there are only finitely many possible
images for each vector. Two distinct natural numbers therefore give the same map
on the entire split part. Comparing the imaginary exponents for these two values
determines both real and imaginary parts. Either conjugator still carries the
Levi subgroups and intertwines the discrete coefficients as required.
