# Removing a nondegenerate family of strings

`stringFrame` proves `StringFrameStatement` by applying
`StringFrame.sesqui` to the bilinear form \(B\), whose scalar map is the
identity. The square-class hypothesis on \(A\) gives the normalization
that `sesqui` asks for, and `sesqui` only uses the second half of
nondegeneracy. The argument is the usual splitting of a
finite-dimensional representation of an \(\mathfrak{sl}_2\) triple with
an invariant form into orthogonal blocks of strings. Here a block is
built from lowest weight vectors in the last nonzero image of the
lowering operator \(L\).

## The semilinear helper

`StringFrame.sesqui` allows a form \(B\) on \(V\) that is linear in the
second variable and semilinear in the first for a ring endomorphism
\(\sigma\) of \(F\), so \(B(tx,y)=\sigma(t)B(x,y)\). Hermitian and
skew-hermitian forms, as for unitary groups, are of this kind. It
assumes the following:

- orthogonality is reflexive, so \(B(x,y)=0\) implies \(B(y,x)=0\);
- \(B\) is nondegenerate in the second variable, so \(B(y,x)=0\) for
  all \(y\) implies \(x=0\);
- \(E,H,L\) are skew for \(B\), \(E\) and \(L\) are nilpotent, and the
  three bracket relations of `StringFrameStatement` hold;
- \(A\) contains \(0\) and \(1\) and is closed under negation;
- for every \(m\ge 0\) and every \(x\) with \(c=B(x,E^m x)\ne0\), some
  nonzero \(t\) satisfies \(\sigma(t)\,t\,c\in A\).

Its conclusion is the conclusion of `StringFrameStatement`: a basis
indexed by \(\operatorname{Fin}(\dim_F V)\) with \(B(v_i,v_j)\in A\) and
\(B(v_i,Ev_j)\in A\). In the bilinear case \(\sigma\) is the identity,
and the last assumption is the square-class hypothesis applied to
\(c\).

The proof works inside a subspace \(P\) that is stable under \(E\) and
\(L\) and satisfies \(P\cap P^\perp=0\), where
\(P^\perp=\{x : B(y,x)=0 \text{ for all } y\in P\}\). For each such
\(P\) it produces a spanning set \(S\) of \(P\) with \(B(x,y)\in A\) and
\(B(x,Ey)\in A\) for all \(x,y\in S\). Nondegeneracy in the second
variable gives \(V\cap V^\perp=0\), so the construction applies to
\(P=V\). A basis indexed by \(\operatorname{Fin}(\dim_F V)\) taken from
the resulting spanning set of \(V\)
(`Submodule.exists_fun_fin_finrank_span_eq`) inherits both entry
conditions.

## The maximal lowering image

Let \(P\ne0\). Nilpotence of \(L\) gives a least \(m\) with
\(L^{m+1}P=0\). Then \(W=L^mP\) is the last nonzero image of \(P\) under
powers of \(L\). Induction on \(k\) using \([E,L]=H\) and \([H,L]=-2L\)
gives
\[
 L^{k+1}Ex=EL^{k+1}x-(k+1)\bigl(H+k\bigr)L^kx .
\]
Let \(v=L^mx\in W\) with \(x\in P\). Then \(L^{m+1}x=0\), and
\(L^{m+1}Ex=0\) because \(P\) is \(E\)-stable. This gives
\(Lv=0\), and since \(m+1\ne0\) in characteristic zero, also
\(Hv=-mv\). Along the string of such a \(v\), induction on \(i\) using
\([E,L]=H\) and \([H,E]=2E\) gives
\[
 HE^iv=(2i-m)E^iv,\qquad LE^{i+1}v=(i+1)(m-i)\,E^iv .
\]
For \(i>m\) the coefficient \((i+1)(m-i)\) is nonzero, so
\(E^{i+1}v=0\) forces \(E^iv=0\). Descending from a power of \(E\) that
vanishes gives \(E^{m+1}v=0\). For \(k<m\) the coefficient is also
nonzero, so \(v\ne0\) implies \(L^kE^kv\ne0\) for all \(k\le m\), and
in particular \(L^mE^mv\ne0\).

Choose a nonzero \(w\in W\). The vector \(L^mE^mw\) is nonzero and lies
in \(P\), so \(P\cap P^\perp=0\) gives \(x\in P\) with
\(B(x,L^mE^mw)\ne0\). Skewness of \(L\) moves the power to the first
slot: \(B(x,L^mE^mw)=(-1)^mB(L^mx,E^mw)\). Hence the form
\[
 C(u,v)=B(u,E^mv)
\]
is not identically zero on \(W\times W\).

## The two cases for paired vectors

Next we choose finitely many vectors \(v_i\in W\) and a partner map
\(d\) on their indices. We require \(C(v_i,v_j)\in A\) for all
\(i,j\), and \(C(v_i,v_{d(j)})\ne0\) exactly when \(i=j\).

- If \(C(u,u)\ne0\) for some \(u\in W\), the normalization gives
  \(t\ne0\) with \(C(tu,tu)=\sigma(t)\,t\,C(u,u)\in A\). Take the single
  vector \(tu\), which is its own partner.
- Otherwise \(C(u,u)=0\) for every \(u\in W\). Take \(u,v\in W\) with
  \(C(u,v)\ne0\) and replace \(v\) by \(C(u,v)^{-1}v\), so that
  \(C(u,v)=1\). Expanding \(C(u+v,u+v)=0\) gives \(C(v,u)=-1\). Take
  the two vectors \(u,v\), each the partner of the other. All entries
  of \(C\) on them lie in \(\{0,1,-1\}\subseteq A\).

## The strings and their span

Put \(u_{i,k}=E^kv_i\) for \(0\le k\le m\). Let \(u,v\in W\). Since
\(\sigma\) fixes integers, skewness of \(H\) and the weights \(2k-m\) and
\(2l-m\) give \(B(E^ku,E^lv)=0\) unless \(k+l=m\). When \(k+l=m\),
skewness of \(E\) gives \(B(E^ku,E^lv)=(-1)^kC(u,v)\). With partner
\(\delta(i,k)=(d(i),m-k)\), therefore, \(B(u_a,u_{\delta(b)})\ne0\)
holds exactly when \(a=b\).

Let \(U\) be the span of the \(u_a\). The pairing gives
\(U\cap U^\perp=0\) and \(U+U^\perp=V\):

- If \(x=\sum_a f_au_a\) lies in \(U\cap U^\perp\), reflexivity gives
  \(0=B(x,u_{\delta(b)})=\sigma(f_b)B(u_b,u_{\delta(b)})\). Hence every
  \(f_b\) vanishes.
- For any \(x\), subtracting
  \[
   \sum_b\frac{B(u_b,x)}{B(u_b,u_{\delta(b)})}\,u_{\delta(b)}
  \]
  from \(x\) leaves a vector orthogonal to every \(u_a\). This step uses
  only linearity in the second variable.

The span \(U\) lies in \(P\). It is nonzero, since each \(u_a\) pairs
nontrivially with its partner. It is \(E\)-stable because
\(E^{m+1}v_i=0\). It is \(L\)-stable because \(Lv_i=0\) and \(LE^{k+1}v_i\)
is a multiple of \(E^kv_i\). Since \(Eu_{j,l}=E^{l+1}v_j\), the pairing
formula with \(l+1\) in place of \(l\) still applies. So each entry
\(B(u_a,u_b)\) and \(B(u_a,Eu_b)\) is \(0\) or \(\pm C(v_i,v_j)\), and
hence lies in \(A\).

## The inductive argument

Put \(Q=U^\perp\cap P\). Since \(U\) and \(P\) are stable under \(E\)
and \(L\), skewness makes \(Q\) stable as well. From \(U\subseteq P\)
and \(U+U^\perp=V\), the modular law gives \(U+Q=P\). Hence
\(Q\cap Q^\perp\subseteq P\cap P^\perp=0\). Since \(U\ne0\) and
\(U\cap U^\perp=0\), \(Q\ne P\), so \(\dim Q<\dim P\).

Strong induction on \(\dim P\), with the empty set for \(P=0\), gives a
spanning set \(T\) of \(Q\) with both entry conditions. Let \(S_U\) be
the set of string vectors \(u_a\). The union \(S_U\cup T\) spans \(P\),
and all cross terms vanish:

- for \(x\in S_U\) and \(y\in T\), both \(y\) and \(Ey\) lie in
  \(Q\subseteq U^\perp\), so \(B(x,y)=B(x,Ey)=0\);
- for \(x\in T\) and \(y\in S_U\), both \(y\) and \(Ey\) lie in \(U\),
  so \(B(y,x)=B(Ey,x)=0\), and reflexivity gives
  \(B(x,y)=B(x,Ey)=0\).

Since \(0\in A\), the union satisfies both entry conditions.
