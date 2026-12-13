# Affine transport of continued real quarter turns

Let \(w\) and \(w^{-1}\) project to monomial matrices with adjacent
permutation \(σ=(i\ j)\), and let \(l\) denote the given canonical splitting
of the upper unipotent subgroup. Write \(x(t)\) for the adjacent upper root,
and suppress the homomorphism \(ι\) into the ambient group. For a family \(H\)
write \(K_b(H,η,g,t)=H(η,b l(x(t))g)\).

`KPRealQuarterTurnTransportStatement` assumes upper unipotent invariance
of \(F\) and \(R\), and a normalized continuation \(M\) of the integral
of \(K_w(F)\). Fix a parameter \(ν\) in the forward half-space and a
parameter \(ν'\). Let \(b\) lie over a diagonal \(a\). Its action on \(F\)
has an entire multiplier \(B\). Each lift of \(a\circ σ\) acts on \(R\)
by an entire multiplier equal to one at \(ν'\). Set
\(G(η,g)=R(η,g)M(ν,g)\). For \(y=b l(u)g\), there are real \(s,α\) with
\(α\ne0\) and an entire \(P\) such that
\[
 K_{w^{-1}}(G,η,y,t)=P(η)K_{w^{-1}}(G,η,g,s+αt),\qquad
 P(ν')|α|^{-1} F(ν,g)=F(ν,y).
\]

The proof uses the pointwise calculation underlying
`kpRealSimpleBorelCovariance`. In `kpRealSimpleBorelKernel`, conjugating the
upper root by the diagonal scales its parameter by \(α=a_i^{-1}a_j\).
Removing the root entry \(s+αt\), with \(s=u_{ij}\), leaves a unipotent
that stays upper triangular under the monomial conjugation. Uniqueness of
the lifted splitting justifies these calculations in the cover.

`kpRealQuarterTurnCovariance` transfers the integrated formula to normalized
values by `kpRealRootValue_eqOn`, giving upper unipotent invariance in
particular. Apply this to \(b'=w^{-1}bw\) over \(a'=a\circ σ\).
With \(J(a)=|a_i^{-1}a_j|^{-1}\), the multiplier on \(M(ν,\cdot)\) is
\(B(ν)J(a')\). If \(D\) is the multiplier of \(b'\) on \(R\), the pointwise
calculation for the reverse kernel therefore gives
\(P(η)=D(η)B(ν)J(a')\). The second identity follows from \(D(ν')=1\)
and \(J(a')J(a)=1\).
