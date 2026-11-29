# Rank torsion for points of finite free Hopf algebras

Let \(H\) be a commutative and cocommutative Hopf algebra, finite free over
a nontrivial commutative ring \(R\). For each \(R\)-algebra map \(x:H\to C\)
with \(C\) commutative, `pow_finrank_eq_one` states that the convolution
power of \(x\) by the rank of \(H\) is the counit point.

The norm calculation uses the two convolution algebras on \(H\) and
\(H\otimes_R H\). A basis of the first leg gives a basis of the larger
convolution algebra over the smaller one. The shear automorphism sends
the unit coming from the first-leg point to its product with the point
from the second leg. Taking norms and cancelling the norm of the unit
gives the rank-power formula. The precomposition homomorphism is the
one from `FiniteHopfConvolutionPower`.

Milne, *Algebraic Groups* (2017), Proposition 11.32, printed p. 221,
gives the field case. The discussion following Corollary 11.33 records
the corresponding result for finite locally free commutative group
schemes over arbitrary bases. The proof here uses the same convolution
norm calculation in a finite free basis over the base ring.
