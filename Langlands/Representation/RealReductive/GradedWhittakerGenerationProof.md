# The weighted word filtration of a Lie action

`gradedWhittakerGeneration` establishes `GradedWhittakerGeneration` using
`filteredWhittakerGeneration`. Write \(B(Z)=A(Z)-\psi(Z)I\) and
\(N_i=B(X_i)\). The proof takes
\[
 F_m= U\cap\bigcap_{\sum w_{i_a}>m}\ker(N_{i_1}\cdots N_{i_s}).
\]
The empty word ensures \(F_m=0\) for \(m<0\). Appending \(i\) on the
right shows that \(N_i F_m\subset F_{m-w_i}\), since \(N_i\) also
preserves \(U\). Conversely, for \(m\ge0\), a vector \(v\in U\)
belongs to \(F_m\) if \(N_i v\in F_{m-w_i}\) for every \(i\).
Indeed, any word of weight greater than \(m\) has a last letter.
Taking \(m-1\) in this test gives the degree detection condition for
positive \(m\).

## Degrees of arbitrary homogeneous operators

By `weight_bracket` the bracket of homogeneous elements has the sum of
their weights. For a homogeneous \(Z\) of positive integer weight \(k\),
the spanning hypothesis and real linearity put \(B(Z)\) in the complex
span of the \(N_i\) of weight \(k\). Thus \(B(Z)F_m\subset F_{m-k}\).
Since \(\psi\) vanishes in weights above one, it follows that
\[
 A(Z)F_m\subset F_{m+1-k}.
\]
The proof of `raise_weight` extends this inclusion to every integer
weight. For \(k\le0\) and \(m\ge0\), test membership by applying \(N_i\)
and use
\[
 N_i A(Z)v=A(Z)N_i v+A([X_i,Z])v.
\]
The first term has input degree \(m-w_i\) and the second has operator
weight \(w_i+k\). Both have target degree \(m+1-k-w_i\). This is
strictly smaller than \(m+1-k\), so the recursion works by induction on
a natural number strictly above the target degree. Negative input
degrees give only the zero vector.

## The normalized operators

Set \(c_i=\psi([X_i,Y_i])^{-1}\) and \(T_i=c_i A(Y_i)\). These operators
raise the degree by at most \(w_i\). For \(j>i\), the bracket
\([N_j,N_i]=B([X_j,X_i])\) is in the span of operators with weight
\(w_j+w_i\), all indexed after \(j\) by monotonicity. For \(j\ge i\),
the bracket \([X_j,Y_i]\) has positive weight \(w_j+1-w_i\), so
\[
 ([N_j,T_i]-\delta_{ij}I)v=c_i B([X_j,Y_i])v
 \in F_{m+w_i-w_j-1}\qquad(v\in F_m).
\]
Here the scalar part is exactly the indicated Kronecker delta by the
assumptions on \(\psi\). Finally \(F_0\) is killed by every \(N_i\)
and hence lies in \(S\). Stability of \(S\) under each \(A(Y_i)\)
implies its stability under \(T_i\). The filtered criterion now gives
\(F_m\subset S\) for every \(m\).
