# Central action of the signed discrete series family

`Cartan.Frame.Family` attaches a set of Hilbert representations of the classical factor with the indicated type C or D frame to a standard real class $x$. Membership requires a presentation by the Weil blocks of `WeightModel`, admissible weights, an increasing chamber and signs, and a discrete occurrence with nonzero numerator coefficient at the resulting genuine character. This definition is independent of any proposed packet central character. The comparison with the full Langlands packet and the realization of the frame for a particular group are separate questions.

For a discrete class and a compact Cartan with independent frame forms in a group satisfying `IsConnectedRealPoints`, `family_nonempty` uses `Frame.standardCoroots` from `ProductRealReflect` and `Frame.realize` from `ProductRealChamberSeed` on the chamber of `ProductRealChamber`. Every member is a discrete series modulo the split component with trivial split character.

`scalarData` uses `StandardImage` with the real mark and the character `scalarCentre` on a chosen commutative test group. `Discrete.toScalarData` transfers discreteness to these data using the actual direct sum theorem `Parameter.directSumL` and `standardImage_realSum`. It makes no assertion about the original character field of the input data.

Suppose the test group maps to the Cartan central subgroup and all its coordinates equal a single character $a$ with $a^2=1$. For every family member `Family.action` gives the action on every vector by
$$
 a^{\operatorname{scalarHalf}(x)} / a^{\operatorname{rhoSum}(s)}.
$$
The proof transfers discreteness to the member's own presentation of $x$, uses `DiscreteOccurrence.action` and evaluates `Frame.central` on the given element. This includes elements outside the identity component of the Cartan. `Family.character_iff` gives uniqueness even if one tests the character on a single nonzero vector per element, since the representation is irreducible on a nonzero space.

Finally `Discrete.common_scalarData` specializes `Discrete.scalar_common` to the standard image and these scalar tests. The two corrected systems of central tests have common scales. This is the local compatibility step for the auxiliary class in the proof of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Lemma E.3.1, equation (♭). It does not construct a global automorphic parameter.
