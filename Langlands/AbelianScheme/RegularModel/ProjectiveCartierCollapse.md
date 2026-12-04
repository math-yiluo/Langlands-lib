# The projective image that collapses a Cartier divisor

Let $J$ be the invertible ideal of a nonempty reduced divisor $E$ in a reduced proper scheme over an affine base. Assume that $E$ lies over a single closed point of the base. Given a very ample bundle $A$, twist it by $dE$ with $d>0$. If a section of this twist generates along $E$, adjoin that section to the old coordinates multiplied by the power of the Cartier section.

The new morphism sends $E$ to a closed point on the last coordinate section. The old coordinate charts cover precisely the complement of $E$. There the old projective embedding shows that the new map is a monomorphism. After passing to the scheme-theoretic image, properness makes the restricted map a closed immersion, and reducedness and surjectivity give an isomorphism off the image point. The resulting `CurveCollapse` records the proper image, the collapsed fibre as a set, and the isomorphism on the complement.

This construction is the projective morphism in Stacks Project, *Resolution of Surfaces*, Lemma 16.8 (tag 0C2M).
