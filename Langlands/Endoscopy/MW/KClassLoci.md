# Testing the two loci in a common geometric component

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.3, p. 5 and I.1.11, pp. 16–17, use the semisimple and strongly
regular loci of the component spaces. In I.4.7, pp. 85–86, the conjugacy
test uses geometric transport between these components.

`KClassLociStatement` relates the two descriptions. For a tagged real point
$p$ and any component $i$, `K.geomPoint i p` is its geometric image under
the frame, including the change of origin. Semisimplicity of $p$ is
equivalent to preservation of a geometric Borel pair at this image. Strong
regularity of $p$ is equivalent to existence of a `RegularModel` at the
image. In particular both conditions are constant on the geometric
conjugacy classes of real points and hence on the stable classes of (st1).

This follows from scalar extension and descent of the two tests together
with transport of the adjoint automorphisms. The torus test applies to
the identity component of the stabilizer. Commutativity applies to the
full stabilizer, including its other components.
