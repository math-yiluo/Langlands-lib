# Finite Gram data for the rational unitary action

`UnitaryRegular.unitaryNilFinite` proves `UnitaryNilFiniteStatement`:
for a nonarchimedean local field \(F\) of characteristic zero, a
nonsquare \(a\in F^\times\), \(K=F(\sqrt a)\) and the signed
antidiagonal matrix \(J\) of size \(n\), the rational unitary group
\(\{g\in\mathrm{GL}_n(K)\mid g^*Jg=J\}\) acting by conjugation
(`Generic.unitaryAdjoint`) has finitely many orbits on the nilpotent
elements of `UnitaryRegular.lieSpace`. The acting group is the group
of \(F\)-points of the unitary group, realized by matrices over \(K\).
Normalization of the pairings uses square classes of \(F\).

## Two general matrix lemmas

The module proves two public theorems over an arbitrary field \(K\)
with an involution `star` (a `StarRing` structure, possibly trivial),
for square matrices indexed by a finite type and with \(X^*\) the
conjugate transpose.

`UnitaryRegular.NilFrame.remove`. If \(P,R\) are invertible and
\(P^*BP=R^*CR\), then \(g=PR^{-1}\) satisfies \(g^*Bg=C\).

`UnitaryRegular.NilFrame.frameOfTriple`. Assume \(K\) has
characteristic zero. Let \(Q\) be invertible with \(Q^*=Q\) or
\(Q^*=-Q\). Let \(x,h,f\) satisfy \(Y^*Q+QY=0\) for \(Y=x,h,f\), and
\[
 [x,f]=h,\qquad [h,x]=2x,\qquad [h,f]=-2f,
\]
with \(x\) and \(f\) nilpotent. Let \(A\subseteq K\) contain \(0\) and
\(1\), be closed under negation, and suppose that every nonzero \(c\)
with \(\bar c=c\) or \(\bar c=-c\) has a multiple \(\bar t\,t\,c\in A\)
with \(t\ne0\). Then there is an invertible \(P\) such that all entries
of \(P^*QP\) and of \(P^*(Qx)P\) lie in \(A\).

Neither theorem refers to the quadratic extension. With `star` given
by an involution \(\sigma\) of the field, they apply to any form that
is Hermitian or skew-Hermitian for \(\sigma\), for example the signed
forms whose isometry groups are the fixed groups of the signed twist
`glTwist` in `Generic.SignedFiniteStatement`.

## Proof of `frameOfTriple`

Regard \(x,h,f\) as endomorphisms of \(K^\iota\) through
`Matrix.toLinAlgEquiv'`; they satisfy the same commutator identities.
Put \(B(v,w)=\bar v^{\,t}Qw\), which is semilinear in the first
variable. Each of \(x,h,f\) is skew for \(B\) because
\(Y^*Q+QY=0\). The form separates vectors since \(Q\) is invertible.
It is reflexive in the sense that \(B(v,w)=0\) implies \(B(w,v)=0\),
that is, its orthogonality relation is symmetric; this follows from
\(\overline{B(v,w)}=\pm B(w,v)\) when \(Q^*=\pm Q\).

The normalization required by `Tempered.StringFrame.sesqui` concerns
the values \(c=B(v,x^m v)\). Interchanging the arguments after
conjugation contributes the sign of \(Q\), and moving \(x^m\) to the
other slot contributes \((-1)^m\). Hence \(\bar c=c\) or \(\bar c=-c\),
and the hypothesis on \(A\) applies. `Tempered.StringFrame.sesqui` then
gives a basis \(v_1,\dots,v_N\) with \(B(v_i,v_j)\in A\) and
\(B(v_i,xv_j)\in A\). Reindex it by \(\iota\) and let \(P\) be its
matrix in the standard basis. The entries of \(P^*QP\) and
\(P^*(Qx)P\) are \(B(v_i,v_j)\) and \(B(v_i,xv_j)\).

## Proof of `unitaryNilFinite`

The finite set. `Tempered.NilFrame.entries` supplies a finite set
\(S\subseteq F\) containing \(0,1\), closed under negation, such that
every nonzero \(y\in F\) has some \(t\in F^\times\) with
\(t^2y\in S\). Let \(A\subseteq K\) consist of the elements both of
whose coordinates in the basis \(1,\sqrt a\) lie in \(S\). It is finite,
contains \(0\) and \(1\), and is closed under negation. If \(\bar c=c\)
the \(\sqrt a\)-coordinate of \(c\) vanishes, and if \(\bar c=-c\) the
other coordinate vanishes. For \(c\ne0\) choose \(t\in F^\times\) with
\(t^2\) times the nonzero coordinate in \(S\); since \(\bar t=t\), the
element \(\bar t\,t\,c=t^2c\) lies in \(A\).

The frames. For nilpotent \(X\) in the Lie algebra,
`Generic.UnitaryLowerRank.triple` gives \(h,f\) in the Lie algebra with
\(f\) nilpotent and the three commutator identities, the factor \(2\)
taken in \(F\). With `Generic.UnitaryLowerRank.gram_unit` and
`Generic.UnitaryLowerRank.gram_sign` (\(J^*=\pm J\)),
`frameOfTriple` for \(Q=J\) gives an invertible \(P_X\) with the
entries of \(P_X^*JP_X\) and \(P_X^*JXP_X\) in \(A\).

The code. Record for each \(X\) these two matrices of entries; they
take finitely many values. If \(X\) and \(Y\) have the same record,
`remove` shows that \(g=P_XP_Y^{-1}\) satisfies \(g^*Jg=J\) and
\(g^*JXg=JY\). Cancelling the invertible \(g^*J\) in
\(g^*JXg=g^*J\,gY\) gives \(Xg=gY\), so \(g\) lies in the unitary
group by `Generic.unitary_mem` and \(gYg^{-1}=X\). Hence equal
records give equal orbits, and `Tempered.NilFrame.finite_of_code`
shows that the orbits of nilpotent elements form a finite set.
