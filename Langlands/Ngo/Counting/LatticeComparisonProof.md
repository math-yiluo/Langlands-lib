# Recovering normalized lattice counts by fixed point congruences

`Langlands.Ngo.Counting.latticeComparison` proves
[`LatticeComparisonStatement`](LatticeComparison.md). It gives finiteness of
both twist groupoids in every positive degree and extends eventual equality
of their normalized character masses to every positive degree. Degree one
recovers the conclusion of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Corollary 8.1.14, pp. 140–141, in this scheme setting.

The general argument is the theorem
`Langlands.Ngo.Counting.degreeMassComparison`. It assumes the hypotheses
of `LatticeComparisonStatement` on the two actions, with
`HasFiniteTypeLatticeQuotients` from
[`FiniteQuotientComparison`](FiniteQuotientComparison.md) in place of
`HasFiniteLatticeQuotients`, so the space quotients need not be separated.
It involves no prime \(\ell\): the coefficients lie in any field \(K\) of
characteristic zero. Otherwise its conclusion is that of
`LatticeComparisonStatement`. The proof compares degree \(n\) with
arbitrarily large prime multiples \(np\). It uses geometric points and the
finite component average directly. Characteristic zero permits the use of
rational linear functionals. The argument needs neither a trace formula
nor separatedness of the space quotient.

## Passing to a finite type quotient

Consider one action and write \(A_n\) for `degreeMass`. Start with any
pair of represented lattice quotients \(G\to Q\), \(X\to Y\) of finite
type as in `HasFiniteTypeLatticeQuotients`.
`latticeAction` gives the descended action. By `latticeGroup` and
`latticeOrbit`, the two projections on geometric points are surjective and
the kernel on the group acts simply transitively on the fibres of the
space projection. Both projections commute with Frobenius and hence with
every power. Thus `project_mass` applies `freeQuotient` in each degree,
transferring finiteness from the quotient and preserving the weighted
cardinality for a character pulled back from \(Q\).

The normalization also agrees. The induced map on components has kernel
equal to the image of the lattice. In `neutral_card`, a lift of a neutral
point of \(Q\) can therefore be divided by a lattice element in its own
component. This neutral lift is unique because `componentLattice` gives
injectivity of the component projection on the lattice. If the point is
fixed by a Frobenius power, uniqueness makes its lift fixed as well.
`fixed_neutral` obtains equality of the two fixed neutral orders.

Finiteness uses the initial lattice. For the mass formula, `coinvariants`
factors the given invariant character through the Frobenius coinvariants,
preserving finite order by surjectivity. `refine_lattice` restricts this
factor to the torsion subgroup and applies `latticeChoice` with the factor
itself as extension. The new lattice is the intersection of the old one
with the character kernel. Both quotients still have finite type and the
character descends to a character \(\xi\) of \(Q(\bar k)\) for the new
quotient. Proof irrelevance identifies the finiteness witnesses for the
original twists obtained from the two presentations.

## Fixed point counts and prime multiples

Write \(B\) for the finite component group of \(Q\) and choose one lift
\(s_i\) for each \(i\in B\), independently of the degree. Let \(\tau\)
act by geometric Frobenius on \(Y(\bar k)\). Lang surjectivity makes
\(\xi\) trivial on the neutral kernel. `degreeNeutral` supplies Lang
surjectivity and finiteness of the fixed neutral kernel for every positive
power. With the fixed point finiteness below, `quotient_counts` applies
`componentAverage` to obtain groupoid finiteness and the formula
\[
 A_n=\sum_{i\in B}\frac{\xi(s_i)}{|B|}\,C_i(n),\qquad
 C_i(n)=\#\{y\mid s_i\cdot\tau^n(y)=y\}.
\]

Fix \(n>0\) and \(i\). Put \(T=\tau^n\) and \(f=s_i\cdot T\). By
`finiteFieldPoint`, the group point \(s_i\) is periodic under the
corresponding Frobenius power. For a period \(r>0\), \(T^r\) commutes
with translation by \(s_i\), hence with \(f\). Equivariance gives
\(f^r=t_a T^r\) for some translation \(t_a\), which consequently also
commutes with \(T^r\). The group of geometric points is torsion by
`neutralPoint` and finiteness of \(B\). Raising to an order of \(a\)
therefore gives \(f^m=T^m\) for some \(m>0\) (`common_power`).

Every positive power \(f^j\) has its fixed points among those of
\(T^{mj}\), a finite set. If \(p\) is prime and \(p\equiv1\pmod m\),
then \(f^p=s_i\cdot T^p\). On the finite set fixed by \(f^p\), the
permutation induced by \(f\) has cycles of size one or \(p\).
`fixed_congr` uses `Equiv.Perm.card_fixedPoints_modEq` on this set.
Thus `twist_counts` gives \(C_i(np)\equiv C_i(n)\pmod p\).

## Separating unequal masses

Suppose \(A_n\ne A'_n\). Choose a rational linear functional
\(\varphi:K\to\mathbf Q\) with \(\varphi(A_n-A'_n)=1\).
`sum_congr` multiplies the finitely many moduli for the representatives
and clears the denominators of the rational numbers
\(\varphi(\xi(s_i)/|B|)\). Hence `mass_congr` gives positive integers
\(d,M\) such that for every prime \(p\equiv1\pmod M\),
\[
 d\bigl(\varphi(A_{np})-\varphi(A_n)\bigr)\in p\mathbf Z.
\]
The other action supplies \(e,M'\) independently. By
`Nat.exists_prime_gt_modEq_one`, choose a prime congruent to one modulo
\(MM'\) and larger than both the threshold \(N\) and \(de\). Then
\(np\ge N\), so the masses at \(np\) coincide. Subtracting the two
relations after clearing both denominators gives \(p\mid de\)
(`prime_dvd`), impossible since \(0<de<p\). This proves equality at the
arbitrary positive degree \(n\) and completes `degreeMassComparison`.

## The statement with separated quotients

`HasFiniteLatticeQuotients.finiteType` forgets the separatedness of the
space quotient, so it converts `HasFiniteLatticeQuotients` into
`HasFiniteTypeLatticeQuotients`. `latticeComparison` applies
`degreeMassComparison` to the converted hypotheses. A field isomorphic to
\(\overline{\mathbf Q}_\ell\) has characteristic zero, so the conclusion
applies to the coefficient field of `LatticeComparisonStatement`.
