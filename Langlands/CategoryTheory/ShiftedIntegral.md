# Integration on shifted endomorphisms

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.4.1–7.4.3,
pp. 117–118, constructs a cap product using the trace along the action.
For a proper action the direct image with compact support is right adjoint
to pullback. The following categorical statement isolates how such a trace
acts on shifted maps once its source has been identified with a shift.
The choice of this identification, including any trivialization of a Tate
twist, is external to the statement.

Let $C,D$ be preadditive categories with additive integer shifts, $F:C\to D$
an additive functor commuting with shifts, and $F\dashv R$. Fix objects
$A$ in $C$ and $B,T$ in $D$, isomorphisms $e:FA\simeq B$ and
$t:T\simeq B[n]$, and a map $\tau:RT\to A$. Write $E(A)$ for the direct
sum of the shifted endomorphism groups of $A$, with the left factor
composed after the right factor.

`IsShiftedIntegral` is the following condition on an additive map
$I:E(B)\to E(A)$. For any $P$ in $C$, $u:A\to P[m]$ and $v:FP\to T$,
consider the class in degree $k=n+m$ represented by

$$B\xrightarrow{e^{-1}} FA\xrightarrow{Fu} (FP)[m]
\xrightarrow{v[m]} T[m]\xrightarrow{t[m]} B[n][m]\simeq B[k].$$

Here the arrow labelled $Fu$ includes the shift comparison. The image
under $I$ must be the class in degree $m$ of $u$ followed by the $m$-shift
of $P\xrightarrow{v^\sharp}RT\xrightarrow{\tau}A$, where $v^\sharp$
is the adjoint of $v$.

`ShiftedIntegralStatement` asserts existence and uniqueness of this map.
It takes degree $k$ to degree $k-n$. In degree $n$ it sends $x:B\to B[n]$
to the degree-zero class of $\tau\circ(t^{-1}\circ x\circ e)^\sharp$.
It also satisfies $I(x\cdot F^*y)=I(x)\cdot y$ for all classes, where
$F^*$ denotes `ShiftedEnd.map F e`.
