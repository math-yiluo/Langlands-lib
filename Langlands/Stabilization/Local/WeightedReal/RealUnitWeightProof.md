# Proof of the full Levi comparison

`realUnitWeight` proves `RealUnitWeightStatement` for the real
specialization in Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), V.1.3, p. 474, of the equisingular
formula in II.1.2, pp. 185–186.

## The height hull

Each root restricts to zero on `centralSpace R`, so the zero vector
is regular in this space. Its positive set supplies a parabolic index.
Every vector in the relative space belongs both to the central space and
to its orthogonal complement, hence has norm zero. The image of the
negative heights is therefore the entire relative space. Taking the
convex hull preserves that set. `volume_full` gives the weight
\(dV(\mathfrak a_G^G)\) for every representative of the left quotient.

## The discriminant

In `realDiscriminantRoot_eq`, semisimplicity of the strongly regular
point gives the kernel condition on the displacement of the adjoint
differential and nonvanishing of the moving determinant. The lemma
`movingDet_jordan` in `RealMovingDet` identifies this determinant with
the moving determinant of the semisimple part. The real absolute value
in the transfer definition raises the norm to
\([\mathbb R:\mathbb R]=1\). This gives the asserted equality of
square roots.

## The integral

The full Levi chart fixes every point. Reuse the same centralizer model
at the ambient point and take the identity isomorphism on neutral
components to witness equisingularity. Transport of the quotient measure
along equality of subgroups preserves `orbital`, as `orbital_transport`
shows by substitution. Pointwise constancy of the weight on the quotient
lets us pull the mass outside the integral. Finally
`ArchIntegrals.source_neutral` identifies the remaining product of the
discriminant root and the neutral quotient integral with the normalized
source form `ArchIntegrals.source`, which is defined on the full
stabilizer with the rational component index as a factor.
