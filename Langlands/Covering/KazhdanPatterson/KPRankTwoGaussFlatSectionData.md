# Finite Whittaker section data under flat deformation

The rank-two calculation in §II.3 of Kazhdan and Patterson's
*Metaplectic forms* uses sections normalized on lifts of finite compact
subgroups and Weyl elements. The flat family multiplies each local
section by the adelic Iwasawa height on the corresponding local
embedding. The finite level and Weyl lifts project to integral matrices
at their own places and to the identity at every other place.
Their adelic projections therefore lie in the standard compact
subgroup. Its right invariance and unit height preserve the right
invariance and normalization of the local test vectors. Multiplication
by the height retains the required support containment.

`gaussShiftedOmegaStar` multiplies the given extension of the inducing
character by the diagonal norm character. On the finite level
intersections the diagonal is itself an Iwasawa diagonal of a compact
projection, so the twist is trivial there. On the power center the
shifted extension restricts to the Borel twist of the inducing
character, including its original restriction to the coefficient
group.

`gaussWhittakerFlatSectionData` packages the resulting local factors
for the finite Jacquet integral calculation. Its hypotheses include an
induced restricted tensor and a nonzero value of each complex factor.
Together with the finite normalization, these give a nonzero adelic
tensor value by taking a Weyl lift at each place in \(S\) and the
identity at the other finite places. The induced left laws for the
deformed tensor then pass to its individual factors, giving their
torus and unipotent transformation laws.
