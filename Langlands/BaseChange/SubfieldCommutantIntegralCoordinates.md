# The integral lattice in the commutant coordinates

Let \(E/F\) be an extension of nonarchimedean local fields with valuation
ring \(\mathcal O_E\) identified with the integral closure of
\(\mathcal O_F\) in \(E\). Let \(E\) act \(F\)-linearly on \(F^n\), and
let \(E^\times\) normalize the lattice chain \(L\). The basis underlying
`commutantCoordinates` identifies \(L_0\) with the standard
\(\mathcal O_E\)-lattice. In this basis the coordinates of an element
of the commutant are the matrix of its \(E\)-linear map.

The proof uses the chain over \(\mathcal O_E\) with the same lattices as
\(L\). The lifted bases of its successive layers give the adapted basis.
The membership criterion for that basis at index zero requires each
coordinate to belong to \(\mathcal O_E\). Reindexing through
`commutantEquiv` preserves this condition and gives the basis used by
`toLin_commutantCoordinates`.

This is the index-zero lattice comparison for the adapted coordinates in
J.-L. Waldspurger, *Sur les intégrales orbitales tordues sur les groupes
linéaires : un lemme fondamental*, VI 1 and VI 3, printed pp. 883–885.
