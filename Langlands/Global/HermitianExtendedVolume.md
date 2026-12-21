# Finite covolume after adjoining a hyperbolic plane

`HasFiniteHaarDomain Γ` means that the subgroup Γ is discrete and has a
fundamental domain of finite mass for some left Haar measure. Uniqueness
of Haar measure up to a positive constant and equality of fundamental
domain masses give the same finiteness for every Haar measure. This also
identifies the condition with finiteness of `haarQuotientMeasure` for a
discrete subgroup. A compact set meeting every left orbit suffices.

The transfer lemma `HasFiniteHaarDomain.map` uses a topological group
isomorphism carrying one subgroup onto the other. Pulling back a measurable
fundamental domain gives a fundamental domain with unique representatives.
The pushforward of Haar measure therefore gives the required finite mass.

`hasFiniteHaarDomain_plane_of_stabilizers` is the induction step for a
nonempty diagonal block with symmetric unit entries over a rational division
algebra with involution of the second kind. Assume finite covolume of the
stabilizers at **all** rational levels, including zero. Choose bases and Haar
measures for `exists_normalizedPlaneFamily`. The family gives conull orbits,
invariant nonzero fiber measures and, using the hypothesis, right invariance
of ambient Haar measure. The stabilizer measures furnished by `normalizedHaar`
then satisfy the orbit product and finiteness hypotheses of
`planeVolume_finite_of_stabilizers`. Together with discreteness of the rational
isometries this proves finite covolume for the ambient isometry group.
