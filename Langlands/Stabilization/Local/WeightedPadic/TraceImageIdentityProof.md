# Induction from the full group along the imaginary torus

`TraceImage.identityInduction` proves `TraceImage.IdentityInductionStatement`.
For an admissible source in characteristic zero, a linear form satisfying
`Good` gives a finite linear combination of phases on the imaginary twists
of each irreducible tempered datum. This holds for every full lattice and
every indicated identification of the height image with that lattice.

The proof extends the parameter-zero computation in
`InductionGenerationIdentity` using its measured chart `Generation.FullGroup.levi`
and its equivalence `Generation.FullGroup.evaluation`. In this chart the Levi
and parabolic are the full group, the origin is one and the modulus square
root is constant one.

## Identification of the distributions

`TraceImage.isInduction_id` verifies `IsInduction` for the identity map on
distributions. Fix any compatible transport $R$ and induced action $P$. On
the common model of sections at zero, let $A$ be evaluation at one. For each
parameter $s$, `SameRestriction` gives $(R_s f)(1)=Af$, since the compact
subgroup contains one. The normalized inducing factor at $g$ is precisely
the height character $\chi_s(g)$ because the height origin is zero. By the
translation law in `Induces` and section covariance,

$$A(P.\rho_s(g)f)=(R_s f)(g)=\chi_s(g)\,\pi(g)Af.$$

Thus $A$ defines a representation equivalence to the twist of $\pi$. For
the twisted operator use the second law in `Induces` with all group arguments
equal to one. The character, modulus and phase then equal one, giving
$A(P.\mathrm{origin}_s f)=\tau.A(Af)$. Surjectivity of $A$ implies the
conjugation identity on the entire target space.

Local constancy of the height gives an open kernel for $\chi_s$, so the
twisted representation is admissible. Apply
`BaseChange.twistedDistribution_eq_of_equivalent` with the two operator
identities. The factor at the origin in `imaginaryTrace` is one, which gives
$\tau.\mathrm{traceAt}(d,s)=\mathrm{inducingTrace}(P,s)$.

## Polynomiality

For the given full lattice coordinates, `twistedInduction` supplies $R$ and
$P$ on this chart. The distribution identity holds for every $s$ with this
same pair. Rewriting the family and applying `Good` to it gives membership
in `phaseSpan`. The irreducibility hypothesis is used for this inducing test.
