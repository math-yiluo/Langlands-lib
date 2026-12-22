# The plane stabilizer covolume factor

`IsPlaneMassScale` records two identities for an ambient Haar measure $\mu$,
a stabilizer Haar measure $\kappa$ and a level measure $\xi$. For every
orbit rectangle $R$ with stabilizer piece $E$ and orbit piece $O$ for which
$R$ and $O$ are measurable,
$$
\kappa(E)\xi(O)=s\mu(R).
$$
The uniform scale includes a witness with positive finite ambient mass and
requires $s$ to be positive and finite. The second identity asserts that the
same $s$ multiplies the ambient fundamental domain mass to give the stabilizer
fundamental domain mass.

`HasUniformOrbitScale.changeHaar` uses uniqueness of Haar measure to rescale
both the witness and the identity on all rectangles. For a nonempty diagonal
block with symmetric unit coefficients over a finite dimensional rational
division algebra with involution of the second kind,
`IsNormalizedPlaneFamily.exists_massScale` applies this to every rational
level. The theorem `finitePlaneStabilizers` gives finiteness on all levels,
so the ambient Haar measure is right invariant by `plane_rightInvariant`.
Conullness of the orbit and invariance of the normalized fiber yield the
initial Haar measure with scale one by `normalizedHaar`. After changing
Haar measure, `mass_eq_mul_scale` converts the witness into the identity on
fundamental domains.
