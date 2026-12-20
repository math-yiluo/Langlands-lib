# From the neutral quotients to the auxiliary component group

`Langlands.Ngo.Local.AuxiliaryPicardComparisonStatement` isolates the
comparison of component maps in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§3.9.5–6, pp. 51–52.

Consider an exact sequence of smooth affine commutative groups
\(H\to G\to C\) over the geometric disc with torus quotient, as specified
by the monomorphism, the smooth surjection and the kernel condition on
every scheme test. Assume the generic fibre of \(H\) is connected.
Use the geometric topologies of given ind-scheme presentations and
assume separate continuity of multiplication on both Picard groups.

Write \(M,M_1\) for the cocharacter coinvariants of the original and
auxiliary based data and \(d:M\to M_1\) for `coinvariantMap`. Use a
common splitting field with a primitive rotation and loop evaluations
compatible by restriction of characters. `RealizesCameralComponents`
requires a surjection from loops onto the corresponding coinvariants
satisfying `HasCameralClass`. The given component quotient must be
surjective with finite kernel and send each loop class to the component
of its Picard point. Assume these conditions for both maps
\(q:M\to\pi_0(P_H)\), \(q_1:M_1\to\pi_0(P_G)\), and assume
\(\ker q\subseteq\ker d\).

The conclusion `RealizesAuxiliaryImage` asserts that \(q_1\) is bijective.
The geometric Picard map is a closed embedding with open image. Its
component map is injective, takes \(q(m)\) to \(q_1(d(m))\), and has
image corresponding to the image of \(d\). Every relative identity
component of \(H\) with a finite-type presentation of its Grassmannian
has the same component image under the composite, for the stated
separate continuity hypothesis. This formulation uses the finite
kernel of the auxiliary quotient to recover its bijectivity.
