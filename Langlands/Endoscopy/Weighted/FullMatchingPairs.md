# The full set of rational matching pairs and its surviving part

Waldspurger, *A propos du lemme fondamental pondéré tordu*, §5.4,
pp. 152–154, uses a set of pairs before restricting the torsion
coordinate by the hyperspecial test. This module relates both sets
for one fixed `CommonTwists` family in the integral branch. The
convention for the twist coordinate is that `B.conj y⁻¹` gives
conjugation by $y$ on the left. Thus the torsion point at $y$ is
$y\eta y^{-1}$.

## Extending the Lie representatives

A `CommonTwists.Full` supplies representatives of the rational Lie
classes at **all** the twists, with the prescribed vectors on the
surviving part. The construction `full` starts from the enumeration of
the integral matching. `RepresentsTwistedLieClasses.replace` changes the
sets on the surviving twists to the ranges of the common vectors. The
transport properties give membership, coverage and separation for
these sets. Away from the surviving part the original sets are kept,
including empty sets. `transportedTwist` gives rationality of each
torsion point under `WaldspurgerGroupBound` for `D.G`.

`Full.All` consists of a twist index and a vector in its set of
representatives. `Full.geometric` takes the product of the exponential
and the transported torsion point. The vector is in the exponential
domain by stability under geometric conjugation. Its Galois invariance
and equivariance of the exponential give a rational group coordinate.
The torsion point also has a rational coordinate relative to the
origin. Multiplying in that order gives `lift`, hence a map `point`
into the rational twisted Levi. Its image under the inclusion is the
point used by the original enumeration.

`mem` and `covers` identify the image up to rational conjugacy with
the indexed matching locus on the Levi. `support` shows that an
ambient conjugate meeting the unit forces the twist to survive.
`same_twist` transports a rational Levi conjugator to geometric
coordinates, where the conjugacy criterion of the descent family
forces equality of the two twist indices.

## Restriction and counting

For a chosen refinement `J`, `restrictEquiv` identifies the product
of surviving twists and ordinary classes on the smaller Levi with the
surviving subset of `Full.All`. It uses the inverse of `J.ordinaryEquiv`
and the common vector at each twist. Injectivity uses the injectivity
of these vectors and surjectivity is the prescribed range equality.
`point_restrict` shows equality of the two rational products by the
injectivity of the Levi inclusion.

If one pair in a rational conjugacy fibre survives, then every pair
in that fibre has the same twist and survives. `fibreEquiv` therefore
identifies each nonempty restricted fibre with the entire fibre at the
same rational point. Given the original row model and equality of the
diagram loci under change of representative, `multiplicity` transports
`levi_multiplicity_at` to the full set. For each point in the restricted
image, the full fibre size times the rational component index is the
number of surviving twists, and the fibre size is the corresponding
quotient. This makes no assertion of the same count on discarded fibres.
