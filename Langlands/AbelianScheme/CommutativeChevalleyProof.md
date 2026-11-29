# Chevalley's abelian quotient theorem for commutative groups

`Langlands.AbelianScheme.commutativeChevalley` proves
`CommutativeChevalleyStatement` in every universe. For a smooth quasi-compact
connected commutative group scheme over an algebraically closed field, it
gives a smooth surjective homomorphism to an abelian scheme with smooth,
affine, connected scheme-theoretic kernel. [Bosch, Lütkebohmert and Raynaud,
*Néron Models*, §9.2, Theorem 1 and Chevalley's case, p. 243](https://www.math.stonybrook.edu/~kamenova/homepage_files/Bosch_Raynaud_Neron_Model_tc.pdf#page=250)

## Finding an affine subgroup

`commutativeRosenlichtDichotomy` finds a positive-dimensional smooth connected
affine closed subgroup when the group is nonproper. It uses rational
translation on a proper model with an invariant divisor. The orbit of a
rational point on that divisor lowers residue transcendence degree, giving
a strict generalization of the unit in the orbit fiber. The identity
component of the reduced closure of the rational stabilizer fixes the
point and has positive dimension. The anti-affine kernel acts trivially on
each finite infinitesimal neighborhood of the point. Krull intersection
and faithfulness of translation near the point make that kernel trivial,
giving affineness of the stabilizer component. [Milne, *A Proof of the
Barsotti–Chevalley Theorem on Algebraic Groups*, §4, Proposition 4.1](https://arxiv.org/abs/1311.6060v2)

## The affineness criterion

`commutativeAffinenessCriterion_of_rosenlicht` proves by induction on smooth
relative dimension that a group with only zero homomorphisms to abelian
schemes is affine. In the proper case, the group itself is an abelian scheme,
so its zero identity homomorphism makes it trivial. In the nonproper case,
quotienting by the affine subgroup from the dichotomy gives a smooth
connected commutative group of smaller dimension. The quotient inherits
the vanishing hypothesis because the quotient projection is faithfully flat.
Induction gives an affine quotient, and descent from the affine kernel
makes the projection affine.

## Obtaining the abelian quotient

`commutativeChevalleyReduction` applies the criterion using the minimal
closed support of a smooth connected subgroup `L` with proper quotient
`G/L`. If `L` is nonaffine, a nonzero map from `L` to an abelian scheme
gives a strictly smaller smooth connected subgroup `H`, the reduced
identity component of the map's kernel. The quotient `L/H` is proper,
using the finite kernel after passing to the image. The quotient tower
then makes `G/H` proper, contrary to minimality. The smooth fppf quotient
by `L` has smooth, proper, geometrically connected commutative target,
which gives the abelian scheme. Its scheme-theoretic kernel represents the
subgroup functor of `L` and hence inherits the required smoothness,
affineness and connectedness. [Conrad, *A Modern Proof of Chevalley's
Theorem on Algebraic Groups*, Lemmas 2.1–2.4](https://math.stanford.edu/~conrad/papers/chev.pdf)
