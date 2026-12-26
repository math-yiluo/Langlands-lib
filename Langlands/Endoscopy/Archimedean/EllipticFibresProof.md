# Bounding the fibres by ordinary Weyl stabilizers

`ellipticFibres` proves `EllipticFibresStatement`. The argument compares
normalizing points by the two torsor actions, then compares the operators
on a single irreducible Hilbert representation.

## Phases

Suppose two isometric intertwiners \(V,L\) for the same twisted action
on a unitary irreducible \(\sigma\) have the same multiplier, and \(V\)
is onto. Then \(V^{-1}L\) commutes with \(\sigma\), since the common
nonzero multiplier cancels. By `exists_eq_scalar_of_unitary_commute`
this operator is a scalar. Its value on a nonzero vector shows that the
scalar has norm one. `NormalizerLift.eq_phase_of_intertwines` applies
this argument to lifts at the same normalizing point.

## Comparing the cosets

Fix the lift \(p\), with point \(x\), action \(\sigma\) of \(M\),
operator \(A\) and automorphism \(\alpha\) of \(M\). Choose transport
\(T=(g,e,U)\) of its inducing pair to that of a lift \(q\). Write
\(y\) for the point of \(q\). There is a unique \(n\) with
\(y g = g n^{-1} x\). Transport the automorphism and operator of \(q\)
back along \(e,U\), obtaining \(\beta,V\). The equations are

\[
n\beta(a)=\alpha(a)n,\qquad
\sigma(\beta(a))V=\omega(a)V\sigma(a).
\]

The first follows by computing \(y g a\) in two ways. The second uses
invariance of the character under conjugation. Thus \(A V^{-1}\)
implements the action of \(n\), so \(nM\) is in the Weyl stabilizer.

If a transport \(S\) to a second lift \(r\) gives the same coset,
let \(m=n_S^{-1}n_T\in M\). We have
\(\beta_S(a)m=m\beta_T(a)\), so the phase argument applies to
\(V_S\) and \(\sigma(m)V_T\). Write \(\sigma(m)V_T=zV_S\).
Conjugating by \(g=g_S g_T^{-1}\), with left translation by \(e_S(m)\)
and change of realization by \(U_S U_T^{-1}\), now identifies \(q\)
with the lift of \(r\) of phase \(\omega(g^{-1})z\). Unitarity of
\(\omega\) puts this phase on the circle.

Choose one transport for each section index in the fibre. Since the
section separates phase and conjugacy classes, equality of the cosets
implies equality of indices. The unitary irreducibility used above and
finiteness of the stabilizer follow from ellipticity, in particular the
finite stabilizer clause of `FullCommutant`.
