# Decomposition into rational conjugacy classes

`StableCorrespondence.rationalSplitting` proves
[RationalSplittingStatement](RationalSplitting.md), for the extension
of the invariant sum in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VI.5.1, last paragraph on p. 693.

## Partition and cohomological bound

The comparison between points on the geometric base change and points
with coefficients in the algebraic closure respects extension of rational
points and intertwines the twisting automorphisms. Thus twisted
conjugation on the geometric base change agrees with the endpoint map
for stable conjugacy. A rational conjugator gives a stable transporter
because all its Galois differences are trivial. The equivalence relation
of stable conjugacy therefore puts the whole rational orbit of any member
of $\mathcal O$ in $\mathcal O$. These orbits cover by the identity
conjugator. If two contain a common tuple, both equal its orbit by
composition and inversion of the local conjugators.

At each place choose a representative $p$ with the given finite
centralizer cohomology. All local members are stably conjugate to $p$
and hence geometrically conjugate to it. Apply
[`StableRepresentatives.exists_finite_family`](../../Endoscopy/SimultaneousTransfer/StableRepresentatives.md)
to the full centralizer. Its transporter cocycles give a finite cover
of the geometric orbit on rational points by rational twisted orbits.
Restricting those orbits to semisimple points bounds the set of local
rational orbits. The class of a tuple is the product of its local
classes, giving the desired finiteness over $F_V$.

## Strongly regular classes

In a regular model the full centralizer $Z$ is commutative with torus
identity component $T$. At a finite place the bound follows from
[local toric component cohomology](../../GroupScheme/Rational/LocalToricComponentH1.md).
At an infinite place the absolute Galois group $\Gamma$ is finite
(`GaloisCohomology.finite_closureGalois` in
[the real Brauer comparison](../../GaloisCohomology/Global/BrauerSequence/RealComparison.md)).
Put $n=|\Gamma|$. Over the algebraic closure, $T$ is a finite product of
multiplicative groups, so the $n$th power map is surjective with finite
fibres. The finite group calculation `TorusH1.finite_representatives` of
[local torus cohomology](../../GroupScheme/Rational/LocalTorusH1FinitenessProof.md)
now gives a finite list meeting all cocycle classes of $T$. These
cocycles are defined at finite level since the whole algebraic closure
has finite degree.

The projection of a cocycle of $Z$ to the component group can take
only finitely many values as a function on $\Gamma$. Fix a cocycle
above each realized function. Dividing any cocycle by the chosen one
with the same projection lifts to a cocycle of $T$. Multiplying the
chosen cocycle by the images of the finite list for $T$ covers all
classes in the fibre. This uses commutativity of $Z$ and the difference
and product lemmas of `ToricComponentH1`. The resulting finite list
supplies the full centralizer bound at the infinite places as well.
