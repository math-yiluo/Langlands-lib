# The compact Levi average of the Iwasawa weight

The proof of `ParabolicSphericalInductionStatement` gives compatible
Iwasawa coordinates for the ambient group \(G\) and the zero Levi \(M\).
It formalizes the weight calculation in the proof of Knapp,
*Representation Theory of Semisimple Groups* (1986), Proposition 7.14,
printed pp. 185–187, including (7.41), in the \(ANK\) convention.

## Compatible coordinates

Choose a maximal abelian subspace of the ambient Cartan \(\mathfrak p\)
space containing the parabolic split Lie algebra. The kernel of the
projection onto the parabolic split Lie algebra is a maximal abelian
subspace of the Levi \(\mathfrak p\) space. A simultaneous eigenbasis for
the adjoint operators of the ambient abelian subspace lets one choose
regular directions for both Iwasawa decompositions. The ambient direction
is a sufficiently small perturbation of the parabolic regular element
in the Levi direction. This keeps every nonzero parabolic weight's sign
and uses the Levi direction to determine signs among the zero parabolic
weights. The ambient positive eigenspace sum is therefore the direct sum
of the parabolic positive eigenspace sum and the image of the Levi
positive eigenspace sum.

## The half-traces and the weight

The sum of positive eigenspaces for the parabolic regular element
identifies with the parabolic nilradical under the ambient Lie algebra
inclusion. In one direction this is
`iwasawaNilpotentSpace_le_nilradical`. In the other direction the defining
root space equation at the regular element puts each positive root space
in the corresponding positive eigenspace. The adjoint endomorphisms on
these two models agree under the identification, so their traces agree.
The theorem `ParabolicPair.trace_nilradicalAd` gives the nilradical trace
\(2\rho_P(X)\) at a parabolic split element \(X\).
The Levi component of an Iwasawa split element acts by a traceless
endomorphism on the parabolic sum. Its orthogonality to the split centre
puts it in the span of Levi brackets, and the adjoint endomorphism of
each bracket has trace zero by cyclicity. Conjugating the ambient
endomorphism to the direct sum now gives
\(\rho_G(X+Y)=\rho_P(X)+\rho_M(Y)\) for a Levi split element \(Y\).

Write \(m\in M\) in its \(ANK_M\) Iwasawa form. The parabolic split
exponential commutes with \(m\). The compact Levi factor \(j\) carries
the parabolic nilradical subgroup to itself by conjugation because it
commutes with the exponential of the parabolic regular element in the
contraction characterization. Thus in \(m\exp(X)n k\), the two split
exponentials contribute \(X\) and the Levi projection of \(m\) to the
ambient Iwasawa projection. The nilpotent and compact factors contribute
zero. The half-trace formula gives the weight
\(\exp(\rho_P(X))\exp(\rho_M(H_M(m)))\). Applying this formula to \(jm\)
and integrating over \(K_M\) with probability Haar measure yields the
identity by `sphericalXi_eq_integral_iwasawaWeight`.
