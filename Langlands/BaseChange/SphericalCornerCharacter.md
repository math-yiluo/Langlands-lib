# Spherical corner characters and trace weights

An irreducible admissible representation with nonzero fixed vectors for a compact open subgroup has a fixed line if the corresponding Hecke corner is commutative. A unitary form on the representation bounds the resulting Hecke character by the integral of the absolute value of the test, and adjoint tests conjugate that character whenever inversion preserves Haar measure.

`sphericalCornerCharacter` uses the dimension-one theorem for a commutative corner. It identifies the endomorphism algebra of the fixed line with the scalars and composes this identification with the actual corner action. The ordinary trace is this character. For a twist preserving the subgroup, the induced automorphism of the line has nonzero scalar. The trace at the corner unit equals that scalar, and the twisted trace at any corner test is the scalar times the same Hecke character. No normalization of the twisting isomorphism is assumed.

These identities give the scalar factors for inserting spherical tests into the cuspidal trace comparison of Arthur–Clozel, Chapter 1, §6.3, and Henniart–Lemaire, II.6.3–6.13. The construction uses the fixed-vector trace formulas and the integrated Hecke scalar bound.
