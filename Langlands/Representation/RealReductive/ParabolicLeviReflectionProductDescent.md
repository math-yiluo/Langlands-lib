# Real descent of products of commuting Cartan actions

`ParabolicPair.IsComplexZeroLeviCartanActionRepresentative` says that a
complex unit belongs to the complex zero Levi and acts by conjugation on the
included real Cartan as a specified linear endomorphism.

Suppose a family of commuting Cartan endomorphisms has commuting complex
representatives \(n_i\) with \(\overline{n_i}=n_i^{-1}\). In a shared
monomial chart \(C\) for the complex Cartan centralizer, suppose the cocycle
\(n_i^{-1}\overline{n_i}\) is \(C((-1)^{a_i})\) for an anti-invariant
cocharacter \(a_i\). Then
`isRealizedZeroLeviCartanAction_prod_iff_mem_torusDifferenceLattice`
characterizes realization of a finite subproduct in the full real zero Levi
by membership of \(\sum_i a_i\) in \((1-S)X_*(T)\), where \(S\) is the
cocharacter involution in the chart.

Lean uses `Finset.noncommProd` for the endomorphisms and their representatives.
Induction on the finite set shows that the product lies in the complex zero
Levi and acts by the product of the given endomorphisms. At each insertion
the new inverse representative commutes with the inverse of the previous
product, so \(n^{-1}\overline n\) multiplies the individual cocycles.
Multiplication of their monomials adds exponents. The sum is anti-invariant
by linearity, so the real descent criterion of
`ParabolicLeviCartanActionDescent` applies.

This product calculation gives the lattice criterion used for the real
Weyl quotient in Shelstad, *Orbital integrals, endoscopic groups and
L-indistinguishability for real groups* (1983), §3.7, equations (3.7.4)–(3.7.5).
