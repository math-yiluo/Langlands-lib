# Restriction of the normalized induced model

AGIKMS (arXiv:2410.13504v3), §2.1, Lemma 2.1.3(a) and the proof of
Lemma 2.1.4, use restriction of sections and projection of values to a
constituent on the connected Levi. This module constructs these maps in the
nonarchimedean smooth models, for an open subgroup $H$ containing the radical
$N$ of the supplied parabolic $P=MN$.

`Component.part` is the parabolic in $H$ with groups $P\cap H$, $M\cap H$ and
$N$ viewed inside $H$. The Levi part of an element of $P\cap H$ lies in $H$
since its unipotent part lies in $N$. The unique factorization criterion proves
the semidirect decomposition. `part_projection` identifies the projection by
that same uniqueness. `part_half` uses the invariance of the Haar modulus of
$N$ under the identification with its copy inside $H$. This compares the actual
positive half-modulus twists before applying smooth induction.

For any intertwiner $T$ from the restricted Levi representation to $\sigma$,
`project` takes $f$ to $x\mapsto T(f(x))$ for $x\in H$. It intertwines the
restricted induced action with normalized induction of $\sigma$ in $H$.
`project_flat` gives flatness on the restricted compact model when $T$ is
constant on the underlying carriers. A chosen Weyl lift belonging to $H$ gives
`partLift`, and `moved` uses the same linear map for the transformed actions.

For an index-two subgroup with the given reflection, $P\not\subset H$ implies
$G=PH$. For a Levi equivalence `restrictEquiv` then realizes the restriction
isomorphism of Lemma 2.1.3(a) by `coveredEquiv` and normalized coefficient
transport. `restrict_finrank` proves equality of the full Whittaker dimension
and that of this model in $H$, for a Whittaker subgroup contained in $H$.
The further equality to the inducing multiplicity needs connected heredity.
