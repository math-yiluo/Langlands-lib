# The invariant right orthogonal under specialization

`Langlands.Ngo.Support.polarizedSpecialization` proves
`PolarizedSpecializationStatement`. This is the linear algebra in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Lemma 7.7.5 and its proof,
printed p. 130 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The map $s$ includes the projection to the generic abelian quotient.

Fix any section $\beta$ of $q$ and write $i=s\circ\beta$ and $W=i(A)$.
The equality of pullbacks on $P$ gives
\[
 b(ix,iy)=a(q\beta x,q\beta y)=a(x,y).
\]
If $ix=iy$, then $a(x-y,z)=b(ix-iy,iz)=0$ for all $z\in A$.
Nondegeneracy of $a$ gives $x=y$.

The same identity shows that the restriction of $b$ to $W$ is nondegenerate.
If $ix$ lies in its left radical, testing against all $iy$ puts $x$ in the
left radical of $a$, so $x=0$. Testing a vector $iy$ in the right radical
against all $ix$ likewise gives $y=0$.

Alternation of $b$ implies that $b(v,w)=0$ entails $b(w,v)=0$. With this
property (`IsRefl`) and finite dimensionality of $B$,
`LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate` yields
$B=W\oplus U$, where $U=\{z\in B\mid \forall w\in W,\ b(w,z)=0\}$.
This step only requires nondegeneracy on $W$.

Finally, every $w\in W$ has the form $s(\beta y)$ and is fixed by $\rho(g)$.
For $z\in U$, invariance of $b$ therefore gives
\[
 b(w,\rho(g)z)=b(\rho(g)w,\rho(g)z)=b(w,z)=0.
\]
Thus $\rho(g)z$ belongs to the same right orthogonal $U$.
