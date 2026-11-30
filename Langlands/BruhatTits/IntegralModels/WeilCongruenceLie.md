# Lie module of the Weil congruence kernel

Let \(A\) be a principal ideal domain, \(C\) a finite free commutative
\(A\)-algebra, and \(J\) an ideal of \(C\). The coefficient algebra
`WeilCongruence.pairs` consists of the pairs \((a,c)\in A\times C\) with
\(c-a\in J\), using the image of \(a\) in \(C\). The congruence group
`WeilCongruence.group` is the scheme-theoretic kernel of the map
`WeilCongruence.quotient` on multiplicative Weil restrictions induced by the
first projection \((a,c)\mapsto a\).

`WeilCongruence.lieIdealEquiv` is an \(A\)-linear equivalence from the
actual Lie module of this kernel to \(J\), viewed as an \(A\)-module.
A tangent vector of the kernel maps, under the differential of the kernel
inclusion, to a tangent vector of the Weil restriction of the pair algebra.
Let \((a,c)\) be the coefficient of that vector under
`WeilGm.lieCoefficientEquiv`. By `WeilGm.lieCoefficientEquiv_coefficientMap`,
\(a\) is the coefficient of the image under the first projection, and this
image is the identity tangent vector, so \(a=0\). Membership in the pair
algebra then gives \(c\in J\), and the map sends the tangent vector to \(c\).
The map is injective because the differential of the kernel inclusion is
injective (`Lie.targetMapLinear_injective`) and a tangent vector of the pair
restriction is determined by its coefficient, whose first entry is \(0\).
For surjectivity, let \(j\in J\). The tangent vector with coefficient
\((0,j)\) has trivial image under the first projection, so it lifts through
the kernel's point equivalence on the dual-number test. The kernel inclusion
is a monomorphism, so the lift reduces to the identity because its image
does (`mem_lieKernel_of_comp`).
`WeilCongruence.lieIdealEquiv_apply` states that the ideal coordinate is
the tangent coefficient in \(C\) of the differential of the kernel inclusion
followed by the second projection `coefficientMap (second A J)`.

Let \(K\) be the fraction field of \(A\), with \(e:K\otimes_A C\simeq B\) a
\(K\)-algebra equivalence onto a finite commutative \(K\)-algebra \(B\).
Suppose \(J\) contains the image of a nonzero element of \(A\). Then
`WeilCongruence.integralModel` is an integral model of
\(\operatorname{Res}_{B/K}\mathbf G_m\). Its morphism `WeilCongruence.toAmbient`
to `WeilGm.integralModel A K C B e` is the second projection on the kernel and
the identity on the generic group. `WeilCongruence.lieCoefficientEquiv_lieMap`
states that the actual Lie map of the congruence model sends a tangent vector
with ideal coordinate \(j\) to the generic tangent vector with coefficient
\(e(1\otimes j)\in B\). Its proof applies `IntegralModel.Hom.lieMap_naturality`
to this morphism. The differential of the identity is the identity
(`GenericLie.map_id`). The ambient formula `WeilGm.lieCoefficientEquiv_lieMap`
and `WeilCongruence.lieIdealEquiv_apply` finish the computation.

`WeilCongruence.mem_lieLattice_iff` identifies the Lie lattice of the model.
A generic tangent vector lies in it exactly when its coefficient in \(B\) is
\(e(1\otimes j)\) for some \(j\in J\). The forward direction takes the ideal
coordinate of a preimage under the Lie map. The reverse direction lifts \(j\)
through the inverse of `WeilCongruence.lieIdealEquiv`. It then uses
injectivity of the generic coefficient equivalence.

In the induced-torus case \(T=\operatorname{Res}_{\ell/k}\mathbf G_m\) of the
proof of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Proposition B.6.9, printed pp. 673–674 (one-based PDF pp. 704–705), the
filtration lattice \(\mathfrak t(k)_r\) is read in the coordinate \(\ell\) as
the ideal \(\mathfrak m_\ell^{er}\) of \(\mathfrak o_\ell\). The calculation
here describes the Lie lattice of the congruence model in the same
coordinate for an arbitrary ideal \(J\) of \(C\). Taking \(C=\mathfrak o_\ell\)
and \(J=\mathfrak m_\ell^{er}\) gives \(e(1\otimes\mathfrak m_\ell^{er})\).

- Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`
- SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`

`first_lieCoefficient_inclusion` computes the first coefficient of a tangent vector in the kernel as zero.
