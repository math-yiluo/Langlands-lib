# Existence and uniqueness of the ordinary germ and lifting

`OrdinaryShalikaLaws` is the distribution formulation of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.2.1, p. 260, including (1), for the finite unions of II.2.2, p. 261.
It uses `Germs` with the same fixed Haar coordinates on tests and the dual
coordinates on distributions. The field and character enter through the
orbital test quotient and its evaluations.

For a finite set $C$ in the class space the local dual of the test quotient
near $C$ equals the sum of the individual local duals. The neighborhood
criterion for `nearClasses` is stated explicitly. The transpose of a section
of the local test quotient is a Shalika representative, with the testwise
equation on all nearby geometric distributions.

When the local test quotient is finite dimensional, the ordinary germ is unique.
Every Shalika representative restricts to an `OrbitalGerm.IsGerm` on regular
evaluations. For a locus $V$ that detects the local quotient, every distribution
supported on $C$ then lifts to a finite combination of regular evaluations in
$V$. One can prescribe both a neighborhood of the classes for the indices
and a neighborhood in the sense of `nearClasses` for the combination.

These assertions follow from finite sums and annihilators, local duality and
the regular lifting argument of `OrbitalGermProof`. The condition `Detects`
means that vanishing on $V$ near $C$ implies vanishing near $C$. For the open
dense locus in (1), `denseDetection` gives this condition when evaluations
are continuous and the filter has an open basis. The statement concerns the
linear germs on the test quotient. It does not assert homogeneity under Lie
algebra dilation or establish the local dimension theorem for a specific group.
