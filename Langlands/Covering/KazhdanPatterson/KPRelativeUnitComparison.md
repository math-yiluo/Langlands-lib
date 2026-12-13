# The weighted unit comparison on a centralizer

`RelativeUnitComparison J g u ω a b` compares two integrals for a topological
group $M$. For each common centralizer $C=Z_M(g)=Z_M(u)$ on which $ω$ is
trivial and each regular right invariant measure on $C\backslash M$, it asks for

$$
a\int ω(x)1_J(x^{-1}ux)\,dx=b\int 1_J(x^{-1}gx)\,dx.
$$

The definition evaluates both integrands at quotient representatives. The
centralizer conditions and triviality of the character make the values independent
of that choice. No assertion about convergence is part of this comparison.

This formulation comes from `KPIntegralCentralizerIdentity` and the pointwise
factorization in `KPIntegralStarJordanFactor`. The theorem
`kpIntegralCentralizerIdentity_of_relativeUnitComparison` uses a topological
Jordan decomposition $g=su$, with $s$ integral, $n$ prime to the residue
characteristic and $g^n$ regular semisimple. Take $M=Z(s^n)$, $J=K\cap M$,
and $ω$ equal to the inverse of the commutator character of $s^n$ evaluated
through $ε$. The coefficient $a$ is the Weyl factor at $g^n$ times the inverse
character of the twisted star coefficient at $g$, and $b$ is the Weyl factor at $g$.

Inside $M$, commuting with $g$ implies commuting with its Jordan parts. Conversely,
commuting with $u$ implies commuting with $s^nu^n=g^n$, hence with $g$ by
regularity. The character is trivial on this common centralizer because the
$n$th power of a lift of $s$ commutes with lifts of elements commuting with $s$.
The proof applies the comparison to this subgroup and the given quotient
measure. It evaluates the relative quotient map at each chosen representative,
uses `kpCoveredIntegralUnitFunction_star_mul_of_centralizer` to separate the
constant coefficient from the character, and takes the constant outside the
integral. The weighted comparison itself is a hypothesis.
