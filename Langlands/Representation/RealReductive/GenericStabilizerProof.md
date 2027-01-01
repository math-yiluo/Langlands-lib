# Trace duality and the principal grading

`ParabolicPair.genericStabilizer` proves `GenericStabilizer` using the bracket pairing
of `principalBracketPairing`. Write $T$ for the regular trace pairing, $\mathfrak p_Q$
for a parabolic algebra and $\mathfrak n_Q$ for its nilradical.

## Two facts about parabolic algebras

Multiplication on either side by an element of $\mathfrak p_Q$ preserves the ambient
contracting subspace for the regular unit. Indeed the Levi commutes with this unit,
and the contracting subspace contains the nilradical and is closed under products.
Hence $T(\mathfrak p_Q,\mathfrak n_Q)=0$, since contracted elements are nilpotent.
Conversely, split an element of the Lie algebra as an opposite nilradical component
$V$ plus a parabolic component. Testing against $V^\dagger\in\mathfrak n_Q$ forces
$V=0$ if the element annihilates the nilradical. This proves
`mem_parabolicSubalgebra_iff_traceForm_nilradical`.

For minimal $Q$, `mem_nilradical_of_isMinimal_of_isNilpotent` shows that every
nilpotent $L+N$ in $\mathfrak p_Q$ belongs to $\mathfrak n_Q$, where $L$ is in
the Levi and $N$ in the nilradical. Each power differs from the same power of $L$
by a contracted element. The Levi projection therefore gives nilpotence of $L$.
Minimality places the self-adjoint Levi element $L+L^\dagger$ in the split part,
so it commutes with $L$. Thus $L$ is normal and nilpotent, hence zero.

## A stable intersection

Suppose $f$ vanishes on $I=\mathfrak n_B\cap\operatorname{Ad}(g)\mathfrak n_P$.
By the formula for the annihilator of an intersection, extend the restriction of
$f$ to $\mathfrak n_B$ by a linear form vanishing on $\operatorname{Ad}(g)\mathfrak n_P$.
Represent it on the Lie algebra by $T(Z,-)$ using positivity with respect to the
involution. Then $\operatorname{Ad}(g^{-1})Z\in\mathfrak p_P$ by trace duality.
For $X\in I$, the bracket $[Z,X]$ lies in the conjugated nilradical by the ideal
property. It also annihilates $\mathfrak n_B$ under $T$ since $T([Z,X],Y)=f([X,Y])=0$
there. It belongs to $\mathfrak p_B$ and is nilpotent, so the second fact gives
$[Z,X]\in I$.

## Removing successive degrees

Choose the split grading element $D$ with all simple root values one using
`simpleRootCoordinates`. Each positive root has positive integral degree by its
simple root expansion. We prove by induction from $k=1$ that $I$ lies in the sum
of eigenspaces of $\operatorname{ad}(D)$ of integral degrees at least $k$.
Write $X\in I$ as $U+V$ with $U$ in degree $k$ and $V$ of higher degrees. If
$U\ne0$, choose $Y$ of degree $1-k$ with $f([U,Y])\ne0$ by the principal pairing.
The higher terms in $[V,Y]$ have degree above one, so lie in the nilradical and
are killed by $f$. Thus $T([Z,X],Y)=f([U,Y])\ne0$. But $[Z,X]\in I$ and invariance
makes the trace pairing zero on eigenspaces whose degrees do not sum to zero.
This contradiction gives $U=0$ and proves the induction step. The spectrum is
finite, forcing $I=0$ as required.
