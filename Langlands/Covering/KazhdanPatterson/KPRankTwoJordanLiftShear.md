# Lifting the Jordan shear modulo the split centre

The Jordan coordinates use a lift of the upper shear which varies continuously over the additive adèles. This construction follows from the central kernel and exponent properties of the period projection.

For a surjection $p:G\to H$ with central kernel killed by $n$, let $L(x)$ be the $n$th power of a chosen lift of $x$. Two lifts differ by a central element whose $n$th power is one. Thus $L(p(g))=g^n$. For an open quotient homomorphism this formula proves continuity by descent. It also implies equivariance for conjugation, so $L(x)$ commutes with every lift of any element commuting with $x$. A second descent, through the product of the identity and the projection, gives joint continuity of conjugation by a lift.

Apply this to the covering group modulo the split centre, with the notation $U$ for `jordanAdeleShear`. The definition `jordanLiftShear` is
\[
 W(x) = L(U(x/n)).
\]
Here division is multiplication by the diagonal image of the inverse of $n$ in the number field. By the power formula for $U$, the projection of $W(x)$ is $U(x)$. At rational $x$ we can compute the power using the rational splitting, hence $W$ agrees with the rational lift. Conjugation by a lift of `jordanSection` sends $W(x)$ to $W(tx)$ for the idèle $t$, by equivariance of $L$.

Finally, $W(x)$ commutes with $W(y)$ by the commutation property above. Compute $W(x+y)$ with the lift $W(x/n)W(y/n)$ and take the $n$th power of each commuting factor. This gives $W(x+y)=W(x)W(y)$.
