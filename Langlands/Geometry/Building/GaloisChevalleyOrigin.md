# Galois fixedness of the split Chevalley origin

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Construction 6.1.21, printed pp. 207–208 (PDF pp. 238–239), takes the split
Chevalley valuation of a \(k\)-pinning as the starting point for descent.
Fact 2.9.13, printed p. 116 (PDF p. 147), establishes Galois invariance of
the weak Chevalley system associated to a \(k\)-pinning in the semisimple
simply connected setting. Construction 6.1.21 deduces fixedness of the
split valuation from equivariance of the assignment from weak systems
to valuations under simultaneous transport of roots and root group
elements. The Lean proof uses the simple-root values of the split point.

`GaloisCompatiblePinningData.chevalleyApartment` and `chevalleyOrigin`
take a \(k\)-pinning over a splitting field \(K\), with its descended torus
\(T\) and its normalized, Galois-compatible simple-root maps. They also take
a Chevalley model of the split pinning and an additive valuation
\(\omega:K\to\mathbb R\cup\{\infty\}\) with at least three values. The real
unit order agrees with \(\omega\) on \(K^\times\). The three-value condition
holds for a nontrivial valuation, using the values at zero, at one, and at
a unit of nonzero value.

The pinning identifies its split maximal torus with \(T_K\) in the same
ambient group \(G_K\). Transport along this isomorphism carries both the
split valuation apartment and its distinguished point to the apartment
of \(T_K\). The lemma `chevalleyOrigin_value` reads the transported
valuation at the corresponding character and the same rational point of
\(G_K\).

`SplitPinning.eq_chevalleyApartmentOrigin_of_unitPoint` characterizes the
split point by value zero at the parameter-one point of each normalized
simple-root map. A shift to any other point in the apartment is represented
by a real cocharacter vector. If the two points agree at those unit points,
the vector pairs to zero with every simple root. All roots lie in the
integer span of the simple roots, so the vector vanishes in the reduced
translation quotient.

Finally `galoisAction_chevalleyOrigin` assumes
\(\omega(\sigma z)=\omega(z)\) for every \(k\)-automorphism \(\sigma\) of
\(K\) and every \(z\in K\). It uses the stability of the split apartment
class under the coefficient action. The transformed point still has value
zero at the normalized simple-root unit points because inverse coefficient
transport permutes those root and point pairs. The characterization
identifies that point with the original split origin.

The split point is unadjusted. The restriction to the relative apartment
uses the root-group restriction formulas of Construction 6.1.21.
