# Projecting a unipotent orbital measure

This is the measure comparison needed to transport the ordinary
unipotent indices through a change of central extension in Arthur,
*A stable trace formula II*, §2. It concerns the quotient measures
before normalizing the orbital basis.

`OrbitProjection x e` asks that a continuous homomorphism restrict to
an injection on the orbit of `x` and that every target conjugation on
its image lift to a source conjugation. For locally compact second
countable Hausdorff groups, `OrbitProjection.eval` proves proportionality
of the two orbital integrals under pullback, with a strictly positive
factor independent of the test. It takes `ConjugacyMeasureStatement` as
an input.

The map from the source centralizer quotient into the target group is
continuous and injective. Covering the quotient by countably many
compact sets makes this map a measurable embedding. In particular,
the pushed measure is sigma finite, even though the group homomorphism
can have a large kernel. It is supported almost everywhere on the
desired orbit and is invariant by the conjugation lifting property.
Comparison with the image of the target quotient measure yields the
scalar. The integral identities use measurable embeddings, so they
hold with the Bochner integral convention even without convergence
assumptions.

`GlobalCentralExtension.onHeight` restricts the local product
homomorphism to compatible height domains. When the set of places
contains the infinite places, `orbitProjection` proves the required
properties at a tuple of unipotents. A lift of a target conjugator
can be corrected by a central element to lie in the height subgroup.
Uniqueness of the unipotent lift at each place gives injectivity on
the orbit.
