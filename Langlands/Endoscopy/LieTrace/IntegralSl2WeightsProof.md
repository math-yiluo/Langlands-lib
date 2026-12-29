# Removing the longest weight strings

`Sl2Weights.raise_nilpotent` observes that each nonzero $E^j$ is an
eigenvector of the commutator with $H$ on the endomorphism space, of weight
$2j$. Finite dimensionality and characteristic zero rule out infinitely many
such powers. Reversing the roles of $E$ and $B$ and replacing $H$ by $-H$
gives nilpotence for $B$ as well.

The main induction uses a common exponent $r$ with $E^r=B^r=0$. At $r=0$
the space is zero. Write $r=n+1$ in the induction step. Commuting $B$ past
$E^{n+1}$ using `Langlands.Algebra.pow_succ_mul_eq_of_sl2_pair` gives
$(H-n)E^n=0$. For $y=E^n x$, the vectors $B^i y$ have weight $n-2i$.
The reversed commutation formula and $Ey=0$ give

$$
EB^{i+1}y=(i+1)(n-i)B^i y.
$$

Thus `top_cycle` gives a nonzero scalar $c$ with $E^nB^ny=cy$ for every
such $y$. Interchanging the operators gives an analogous scalar on the
image of $B^n$.

Let $S$ be the subspace of $x$ satisfying $E^n B^i x=0$ for every $i\ge 0$.
It is stable under $B$ by definition. To check stability under $E$, commute
$E$ past $B^i$. The resulting term with $E^{n+1}$ vanishes, and the error
terms vanish because $B^{i-1}x$ lies in the kernel of $E^n$, which is
stable under $H$. The commutator identity now gives stability under $H$.
On $S$ the operator $E^n$ vanishes by definition, and $B^n$ vanishes by
applying the reversed scalar identity to $B^n x$. Induction applies to
these restrictions. The eigenvectors obtained in $S$ remain eigenvectors
in the ambient space.

Finally `span_of_shorter` proves that an arbitrary $x$ differs from an
element of $S$ by a sum of integral weight vectors. For $j$ descending
from $n$ to zero, subtract

$$
c^{-1} B^{n-j} E^n B^j x
$$

from the vector then in hand. This correction belongs to the eigenspace
of weight $n-2(n-j)$. The scalar identity makes the new $E^n B^j x$
zero, and all higher tests remain zero by $B^{n+1}=0$.
