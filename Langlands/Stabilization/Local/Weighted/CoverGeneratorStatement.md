# Passage on measured orbital generators

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.3.3, pp. 348–349, use a calculation as in III.3.1 to
identify the image of an orbital integral, allowing a choice of measure
on the image class. `CoverGeneratorLaws` specifies that calculation for
the forward transpose, including the unipotent generators of III.3.2(2).

A `MeasuredOrbit` uses a subgroup of the rational stabilizer, for example
the neutral centralizer points. It carries a compatible quotient measure
and assumes integrability of ordinary compact test values on that quotient.
Its `value` integrates the equivariant orbital density, defined to vanish
when the character is nontrivial on the chosen subgroup. The common
normalizing scalar `c` in the distribution assertion can include the
square root of the discriminant of the semisimple part.

For each representative `u`, `OrbitTransport` assumes that the map on
quotients given by \(x\mapsto q(x)u\) takes the star quotient measure to
the original quotient measure restricted to that piece. Assume also
normality of the full image, invariance of the star neighborhood and
containment of the central factor in the chosen downstairs stabilizer
subgroup \(H\). With these conventions, evaluating the star integral on
the averaged test gives the original integral divided by
\(\#((H\,q(M^\flat(F)))\backslash M(F))\). Here `fullImage` includes
the central factor. The same factor occurs in the image of the associated
distribution when invariant clopen cuts exist on finite orbit supports.
The formula treats each pair of compatible quotient measures separately.
It does not construct measures compatible across a perturbation family.
