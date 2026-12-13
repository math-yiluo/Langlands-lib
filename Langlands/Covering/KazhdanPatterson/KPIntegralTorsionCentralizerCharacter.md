# Commutator on the centralizer of an integral torsion power

Let $F$ be a characteristic-zero nonarchimedean local field containing a
primitive $n$th root of unity, with $n$ positive and a unit in the integer
ring. Let a central cocycle with values in $\mu_n(F)$ have the prescribed
diagonal torus pairing for the $k$th power of the Hilbert symbol and parameter
$c$. Suppose it splits on the integral subgroup. Let $s$ be integral with
$s^m=1$ for an integer $m$ invertible in the integer ring.

`KPIntegralTorsionCentralizerCharacter` gives a continuous group isomorphism
$f$ from the centralizer of $s^n$ to a product of general linear groups over
finite local extensions $L_i/F$. It identifies the integral subgroup in the
centralizer with the product of the integral subgroups. The corresponding
linear coordinates carry the standard lattice onto the product lattice and
realize the centralizer action componentwise. The power $s^n$ acts by the
scalars $x_i$ of order dividing $m$, which together generate the product of
fields as an algebra. For every $b$ in the centralizer, the commutator
character of $s^n$ at $b$ equals `kpIntegralHilbertProduct` at $f(b)$ with
these scalars, the given power $k$, and the roots of unity transported to the
extension fields.

This is the commutator calculation in the centralizer restriction used in
Kazhdan and Patterson, *Towards a generalized Shimura correspondence*, proof
of Theorem 5.2, p. 212. The proof `kpIntegralTorsionCentralizerCharacter`
applies `integralTorsionCentralizer` to $s^n$. Each $x_i$ generates its field
by projecting the surjective polynomial evaluation onto that coordinate.
`torsionGeneratorUniformizer` thus furnishes a base-field uniformizer in each
extension. The scalar has valuation one by its power relation, and the
primitive root and valuation condition on $n$ pass to each extension. Apply
`kpIntegralCentralizerProductWeight` to the inverse isomorphism using the
integral subgroup criterion and evaluate at $f(b)$.
