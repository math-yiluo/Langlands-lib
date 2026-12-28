# The sum obstruction on simply connected quotients

In the square of Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, Theorem 3.8.1 (p. 58), the upper right entry is a family of local quotient classes, trivial at almost all places. `RestrictedH1sc` imposes precisely this finite support condition. Its basepoint at a place is the class of the trivial cocycle modulo the simply connected relation.

`reductiveSumEquiv` is the bijection from the direct sum of local norm subgroups to this set. Applying each pointed bijection preserves finite support. Injectivity gives preservation in the reverse direction. The inverse uses these supports to build a dependent finitely supported function. `scObstruction` applies this inverse and then `reductiveSum`, landing in the torsion of the global augmentation quotient.

`ReductiveExact` expresses exactness at the middle term of the bottom row. The proof of `reductiveExact_of_cocharacter` specializes the norm detection and sum calculation of `ReductiveSum` given the general cocharacter exactness assertion and an admissible tower.

For any global family of bijections, `total` is localization expressed in coordinates. Its obstruction is zero by the lattice calculation, and exactness of the lower row identifies its image with the zero fiber by transport through the bijections. Under `Localizes`, each component agrees with localization of the given class. This proves finite support and the image description for actual quotient localization under the indicated hypotheses. The image on classes before passage to the quotient requires a further lifting argument.
