# Principal units in coordinates of normalized parahorics

Let \(F\subseteq D\subseteq K\) be a tower with \(K/F\) finite over a
nonarchimedean local field. Write \(e\) and \(f\) for the ramification index
and residue degree of \(D/F\). Fix a composition shape on \(F^n\) with
\(e\dim_D K\) blocks of size \(f\). The theorem `subfieldPrincipalUnitParahoric`
constructs coordinates \(K\simeq_F F^n\) in which \(D^\times\) normalizes
the composition chain and \(\mathcal O_K\) is the standard integral
lattice. In those coordinates, multiplication by a principal unit of
\(\mathcal O_K\) commutes with the \(D^\times\)-action and has an integral
matrix with upper unitriangular reduction. Given starting coordinates also
identifying \(\mathcal O_K\) with \(\mathcal O_F^n\), the coordinate change
belongs to \(\mathrm{GL}_n(\mathcal O_F)\).

The proof begins with the lattice chain of fractional ideals of \(K\).
Multiplication by the given unit belongs to its first unit filtration by
`subfieldPrincipalUnitChain`. The field \(K^\times\) normalizes the chain,
so \(D^\times\) does as well. The complete refinement over \(D\) retains the
zeroth lattice and the first filtration membership. Transport to \(F^n\)
preserves the period, and `exists_linearEquiv_compositionChain_of_period`
identifies each indexed lattice of the refinement with its counterpart in
the specified composition chain. The transported multiplication commutes
with the transported action of \(D^\times\) because both are multiplication
operators on \(K\).

The first unit filtration is contained in the integral general linear
group, so a matrix in that filtration admits an integral lift. Its
difference from the identity lies in the first endomorphism filtration.
The standard basis splits the composition chain. Its jump indices decrease
weakly in coordinate order, so the first-filtration entry bound forces the
difference to vanish modulo the maximal ideal on and below the diagonal.
For the change between two integral coordinate systems, applying the
change and its inverse to the standard basis vectors gives integral
entries for both matrices.

This is a derived coordinate construction for the first Iwahori congruence
hypothesis of VI 3 and the principal-unit factor of VII 1 in
J.-L. Waldspurger, *Sur les intégrales orbitales tordues sur les groupes
linéaires – un lemme fondamental*, printed p. 883 and pp. 886–887.
