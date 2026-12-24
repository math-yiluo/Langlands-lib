# The determinant sign of one good reflection

Fix a packet presentation $q$ at $x$ and a good GL place $j$. Write $n$ for
the dimension of its parameter. Assume that determinant parity kills the
central vector, so that it descends to the full component quotient. The first
part of `ReflectionSignStatement` says that the resulting complex sign on
the image of `q.reflGen j` under `q.componentHom` is $(-1)^n$.

The second part identifies that sign with $\chi(g)$ for the chosen lift
$g$ of the Weyl projection of this same generator. Here $\chi$ is $1$ on
the designated identity component and $-1$ off it. The comparison assumes a
group chart onto the full even orthogonal matrix group identifying the
identity component with the special orthogonal subgroup. Over an extension
containing a square root of the discriminant parameter, the split frame must
read $yg$ or $yg^{-1}$ as the signed permutation matrix for $s$, with $y$
in the identity component. The choice $y=1$ permits a direct reading.

`OneReflectedBlock n s` requires a block correspondence for $s$ or for its
conjugate by the last-axis reflection. The cuts have bound $m$ or $m+1$
in rank $m+1$, allowing the ordinary and enlarged lists of blocks. The
block sign is supported on a single block of width $n$ with value $1$ in
$\mathbf Z/2$, and there is no residual flip. The block permutation is
unrestricted because only the signs contribute to determinant parity.
A lift corrected by a residual reflection need not have this same sign.

This is a derived compatibility for the determinant twist. AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§1.7, p. 24 gives the lift convention for both components. Remark 1.10.1,
p. 29 computes the odd-dimensional orthogonal sign. The formula here uses
the occurrence generator on the parameter side and the parity of the
signed permutation on the group side. It isolates a step in applying the
classical comparison of Appendix D.2, p. 182. Neither existence of the
chart and reading nor normalization of the intertwining integral is asserted.
