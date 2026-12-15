# Weak central eigenspaces for quotient representations of adelic covers

Consider the right regular representation on $L^2(\Gamma\backslash E,\nu)$ for a finite central cover of an adelic group, with invariant measure and continuous orbits. For a family of complex numbers $a(Z)$ indexed by the adelic enveloping center, `quotientCentralEigenspace` consists of the vectors $x$ satisfying

$$ T_{D_Z k} x = a(Z) T_k x $$

for every central operator $Z$ and every test $k$, in the conventions of `CentralCoverConvolutionScalar`. This space is closed as an intersection of kernels of bounded operators. For a connected reductive base group, `exists_le_quotientCentralEigenspace` places each closed irreducible subrepresentation inside such a space by choosing the scalar for each operator using the integrated test theorem.

Suppose now that the measure is a finite Borel measure positive on nonempty open sets. For a vector in this eigenspace with representative $f$ whose pullback to the group is smooth, `coverEnvelopingValue_of_quotientCentralEigenspace` proves the pointwise equations $Zf=a(Z)f$ on the group after pullback. The pointwise formula for integrated translation gives representatives of the test operators. Invariance and an exchange of almost-everywhere quantifiers allow the use of $f$ inside these integrals. The resulting convolutions are continuous by smoothing and the quotient topology. Positivity on opens upgrades almost-everywhere equality to equality everywhere. Applying the pointwise recovery lemma for differentiated tests gives the central equations.
