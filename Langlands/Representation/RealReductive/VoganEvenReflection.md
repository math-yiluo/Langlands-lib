# Even reflections on the inducing character space

`characterStabilizer` is the subgroup of the compact Weyl normalizer preserving the inducing character under conjugation. Membership is equivalent to equality of the translated character with the original. A normalizer element fixing a nonzero vector in the character space belongs to this stabilizer, by the transformation law of `VoganFineEigenspace`.

`IsEvenRoot` is the internal condition that a reduced restricted root admit a normalized triple whose sign has character value one. The fixed-vector argument follows the sign calculation in Vogan (1981), Lemma 4.3.34, printed p. 184. For a fine type the compact generator acts by half the difference of the positive and negative quarter turns. Since the square of the positive quarter turn acts as one on the inducing character space, the two quarter turns agree there. Thus the differential vanishes there. `action_of_eigen` applied with eigenvalue zero shows that the positive quarter turn fixes the space pointwise.

For a fine label, the space contains a nonzero vector. Consequently `even_reflection` supplies a reflection lift in the stabilizer acting trivially on the entire inducing character space.
