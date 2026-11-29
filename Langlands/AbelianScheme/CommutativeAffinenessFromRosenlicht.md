# The commutative affineness criterion from Rosenlicht's dichotomy

`commutativeAffinenessCriterion_of_rosenlicht` derives the affineness
criterion for smooth connected commutative groups over algebraically closed
fields from `CommutativeRosenlichtDichotomyStatement`. The premise is the
commutative case of the dichotomy stated as Proposition 8.25, printed
p. 153, of J. S. Milne, *Algebraic Groups* (2022 corrected reprint), in the
form with a smooth connected affine subgroup. The induction on dimension,
which quotients by the positive-dimensional affine subgroup supplied by the
dichotomy, is the commutative form of the last case in the proof of
Theorem 5.1, p. 9, of J. S. Milne, *A Proof of the Barsotti–Chevalley
Theorem on Algebraic Groups*,
[arXiv:1311.6060v2](https://arxiv.org/abs/1311.6060v2), §5. There the
affine subgroup lies in the center; here the whole group is commutative.

A proper group in the criterion is itself an abelian scheme, using geometric
connectedness over an algebraically closed field. Its identity homomorphism is
zero by assumption. The unit is then inverse to the structure morphism, so the
group is affine.

In the nonproper case the dichotomy supplies a smooth connected affine closed
subgroup of positive dimension. Quotienting by it gives a smooth commutative
connected group of smaller dimension. In Lean, the relative dimension of the
smooth quotient projection is the dimension of its represented kernel. The
composition formula for smooth relative dimension measures the strict
decrease. Every homomorphism from the quotient to an abelian scheme is zero
by cancellation against the faithfully flat quotient projection. The induction
hypothesis gives affineness of the quotient. The projection is affine by
faithfully flat descent from its affine kernel, so the source is affine.
