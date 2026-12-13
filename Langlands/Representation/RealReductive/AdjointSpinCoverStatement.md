# Lifting the adjoint action to the Clifford algebra

For a connected linear real reductive group with realization `R`, take the
real quadratic form $Q(X)=\operatorname{Tr}(L_{X^2})$ on its Lie algebra.
Here $L$ acts on the entire ambient algebra. The statement asks for a
connected linear real reductive group in the same pair of universes, with a
finite central covering homomorphism to the given group. The inverse image
of the chosen maximal compact must be the maximal compact upstairs.

There must also be a continuous homomorphism $j$ from the covering group
into the multiplicative monoid of the real Clifford algebra of $Q$, with
its real vector space topology. Its values are automatically units since
$j(h^{-1})$ inverts $j(h)$. They are fixed by the grade involution, have
reversion norm one and act on Clifford vectors by conjugation through the
adjoint action of the projected element. The degree of the covering is
unspecified. No Cartan or compactness hypothesis on the centre is required.

This is an internal structural statement. The equations come from the
Clifford lifts in `Langlands.LinearAlgebra.CliffordSpinLift`, applied to the
adjoint action, which preserves the regular trace form by cyclicity. Only
the equations on the Clifford coordinate and the intertwining are needed
here. One construction to consider is the identity component of the group
of pairs satisfying those equations, with the original realization on the
first factor. The intended application to `CompactCartanIntegralCoverStatement`
is that on a compact Cartan the adjoint action rotates one plane per pair of
opposite roots. A Clifford lift sees the half angles. This gives a route to
the integrality needed in the covering step of Knapp (1986), Theorem 9.20,
printed pp. 310–311, compatible with the central factor of Borel–Wallach
(2000), II.5.4, printed p. 41. Those passages motivate the application and
do not state the Clifford construction. This page gives no proof.
