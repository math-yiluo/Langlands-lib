# The generic fiber over a connected even orthogonal packet

`OuterGenericFiberStatement` supplies the occurrence count used in
`OuterPairingStatement`. It concerns an even orthogonal residual factor
of positive standard degree in a proper Levi. Use a tempered residual key
\(x\) with zero Arthur element, signs on full representatives and an
injective pairing on full occurrences. Choose a component representative
\(s\) outside the determinant kernel and an outer involution \(\epsilon\).

Assume that the restrictions of the full representations have finite
splittings into irreducibles. Each summand is identified with a connected
model by its tag. Its label on every element of the determinant kernel
must equal the full occurrence's pairing there. Assume `Generic.SmoothStrong`
for these models, with the unipotent subgroup and its character identified
in the full and connected groups. The analytic input
`DetectsOuterGeneric` evaluates a finite combination of matched tests
as one on the endoscopic side. On the full side it detects the scalar
of the involution on Whittaker functionals and vanishes for a nongeneric
occurrence. Assume ECR2 at smaller tempered residual keys.

The conclusions are the strict decrease in degree, exactly two generic
full occurrences, and the identity
\[
 \ell\circ\bigl(\langle s,\pi\rangle\,\pi(\epsilon)\bigr)=\ell
\]
for every full occurrence and every Whittaker functional on it.

To see the upper bound, restrict a nonzero functional to a summand where
it is nonzero. The connected label there is trivial, so the full
character is trivial on the determinant kernel. Every element outside
that kernel differs from \(s\) by a kernel element. Hence the value at
\(s\), a sign, distinguishes the possible full characters and therefore
the generic occurrences.

For the lower bound, apply ECR2 to the detecting combination. The full
sum is twice its endoscopic value because the component index is two.
Each generic term is a sign, since both the pairing and the involution
act by signs, and all other terms vanish. The sum two forces both
occurrences and forces each product of signs to be one.

This deduction combines the normalization of ECR2 and the restriction
diagram of AGIKMS, pp. 22–23, with the residual calculation needed for
Lemma 6.3.1, pp. 106–107, and §D.2, pp. 181–182. The existence of the
detecting tests and the connected genericity assertion are hypotheses.
