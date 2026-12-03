# Prime-to-residue-characteristic division in restricted root filtrations

Let \(K=F^{\mathrm{ur}}\), let \(q:S\to T\) be a homomorphism of split tori,
and let \(T\) be the maximal split torus of the upper building datum. Take
a nonzero character \(\beta\) of \(S\) whose multiples \(m\beta\), \(m\ge 2\),
are absent from the roots for the restricted torus action. The subgroup
`torusRestrictedDepthFiltration` for \(\beta\) lies in the actual restricted
root group. `RestrictedRootDepthPrimeToPStatement` says that it is abelian
and its \(n\)-th power map is bijective when the residue characteristic does
not divide \(n\), at every extended depth.

The root representative has vector coordinates of weight \(\beta\) by
`RelativeRoot.exists_weightVectorCoordinates_of_noHigherRoots`. In
particular its rational points commute. Choose a lower cocharacter
\(\nu\) with positive pairing \(e=\langle\beta,\nu\rangle\).
The degree \(n\) is a unit of the normalized valuation ring. The point
\(q(\nu(n))\) lies in the character-valuation kernel. Its conjugation
preserves the weighted filtration by axiom V6, first at ordinary depths,
then at strict depths by the directed union and at infinity by triviality.
The inverse conjugation also preserves the filtration.

In the vector coordinates this conjugation multiplies each coordinate by
\(n^e\), the value of the weight at \(\nu(n)\). Because the coordinate map
is an isomorphism of groups, this is the \(n^e\)-th power map. If two
\(n\)-th powers agree, their \(n^e\)-th powers agree and conjugation gives
equality of the points. For a point \(g\) in the filtration, apply the
inverse conjugation to \(g\) and raise the result to \(n^{e-1}\). Its
\(n\)-th power is \(g\).

This argument supplies prime-to-residue-characteristic division for the
commutative doubled fibre in the fixed-point comparison of Kaletha and
Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition 12.8.5,
printed pp. 462–463 (PDF pp. 493–494). It uses the torus conjugation axiom
V6 of Definition 6.1.2, printed p. 199 (PDF p. 230), and the root
filtrations with the extended-depth conventions of corrected §1.6
(November 2024 corrections, PDF pp. 21–22).
