# Comparing lifts through a common central quotient

Consider the [Lie orbit factor](LieOrbitFactor.md) for a group $S$ acting
at a rational base point $x$. Assume that the centre of $S$ fixes $x$ and
identify the stabilizer with the abelian group $A$ via $e$.

`LieAuxiliaryTori` records the following geometric point data for a central
enlargement. The original pinned torus $P_0$ maps to $S$ by $k$ and to the
enlarged pinned torus $P$ by $i$. The original centralizer torus $A$ maps
injectively to the enlarged centralizer torus $B$ by $j$. The quotient
maps $p:P\to C$ and $q:B\to C$ have kernels $i(P_0)$ and $j(A)$.
A common central group $Z$ maps to both tori by $z_p,z_q$, giving the same
surjection to $C$. The five maps $k,i,j,z_p,z_q$ are Galois equivariant.
The compatibility on the centre says that when $i(r)=z_p(z)$, the element
$k(r)$ is central in $S$ and $j(e(k(r)))=z_q(z)$.

For $U\le P$, `pinImage` consists of the elements $k(r)$ such that
$i(r)z_p(z)\in U$ for some geometric $z$. This definition allows the
central correction to be taken over the splitting closure. It does not
assert compactness of any particular subgroup.

## The character calculation

Let $a\in U$ be Galois fixed and $b\in B$ satisfy $p(a)=q(b)$.
`exists_adjointCocycle` produces an element of `pinImage` with rational
adjoint image and computes its character by a locally constant cocycle $c$
in $A$ satisfying
\[
   j(c(\sigma))= b/\sigma(b).
\]
Indeed, choose $z$ over $p(a)$ and write $a=i(r)z_p(z)$ and
$b=j(w)z_q(z)$. Then $i(r^{-1}\sigma(r))=z_p(z/\sigma(z))$. Thus
$t=k(r)$ has central defect. The transporter $g=t e^{-1}(w)^{-1}$
has the same endpoint as $t$ because the second factor belongs to the
stabilizer. The orbit invariant is therefore unchanged. The image of
$e(g^{-1}\sigma(g))$ under $j$ is
\[
   j(w) z_q(z/\sigma(z)) j(\sigma(w))^{-1}=b/\sigma(b).
\]
This argument derives the formula from the two kernel equalities and the
central compatibility. It requires no extension of the action on $x$ to
the enlarged group.
