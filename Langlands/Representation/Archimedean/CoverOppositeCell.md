# The opposite cell of a lifted minimal parabolic

Bernstein–Krötz, *Smooth Fréchet Globalizations of Harish-Chandra Modules*,
arXiv:0812.1684v3, §§12.1.2–12.1.3, pp. 53–54, describe the open opposite
cell in \(P_{\min}\backslash G\) and its compact picture \(M\backslash K\).
Inversion gives the right quotients \(G/P_{\min}\) and \(K/M\), whose
convention is lifted here. The subgroup `coverContractingParabolic` pulls
back the product of the Levi centralizer with the positive contracting
subgroup of `ParabolicContraction`.

For uniqueness of the opposite factor, write \(u=zn\) in the linear
contracting parabolic. If \(u\) is opposite contracting, \(u-1\) is a vector
contracted by inverse powers of the opposite regular unit. Its decomposition
\(u-1=(z-1)+(u-z)\) consists of a commuting term and a term contracted in the
positive direction. The trace form pairs \(u-1\) to zero with the first term
by commutation and with the second because the algebra involution interchanges
the two contraction spaces. Positivity gives \(u=1\). On the cover the
projection of a lifted nilradical element belongs to the corresponding linear
nilradical. Injectivity of projection on the lifted minimal opposite
nilradical then gives uniqueness on the cover.

The regular adjoint action decomposes the Lie algebra into real eigenspaces.
The opposite nilradical comprises the negative eigenspaces. Regularity
identifies the zero eigenspace with the centralizer of the split component,
so the parabolic subalgebra comprises the nonnegative eigenspaces. These
two sums are complementary.

The two-factor exponential coordinates of `IsExpLieAlgebra.exists_exp_mul_exp`
give a local factorization near the identity in the linear group. The first
factor lies in the opposite unipotent, and the second in the contracting
parabolic, which contains the exponentials of the parabolic subalgebra.
Lifting the first factor gives a continuous opposite representative
of each nearby coset. Translation by opposite unipotent elements gives
openness at every point of the orbit. Thus the orbit map and its
parametrization by the opposite Lie space are open embeddings.

The compact subgroup intersects the contracting parabolic in the lifted
zero Levi. Every coset has a compact representative by the compact-first
Iwasawa decomposition. The map of compact cosets to contracting cosets is
open since the inverse image of an open set of compact cosets under the
compact coordinate is open, and the contracting quotient projection is
open. The resulting homeomorphism transfers the opposite logarithmic chart
to the compact homogeneous space.
