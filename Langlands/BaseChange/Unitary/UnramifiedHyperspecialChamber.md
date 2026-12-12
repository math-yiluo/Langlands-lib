# The hyperspecial level and the positive coroot chamber

`UnramifiedHyperspecialChamber` states three properties for any rational Borel and root models over a nonarchimedean local field. Write \(P=MU\) for the Borel on points and \(K\) for the integral level.

* The torus projection of \(P\cap K\) is contained in \(M\cap K\).
* Every class in the point Weyl group has a representative in \(K\).
* There is a real additive functional on the valuation lattice strictly positive on all the specified positive coroots. The set of coroots may be empty.

The first assertion gives the projection condition of `BorelData.IsIwasawa`. The second gives the representatives used in the intertwining integral. The third gives a single direction entering all the convergence cones at once.

## Origin

Casselman, *The unramified principal series of p-adic groups I*, §1, printed pp. 391–393, takes representatives in the good special compact and uses the compact torus and unipotent factors. The projection property in these coordinates follows from compactness of the projected subgroup and torsion-freeness of the valuation lattice. The direction is the interior of the chamber dual to the positive coroot cone, expressed in the uniformizer coordinates used in the rank-one calculation of §3, pp. 397–399. This is a derived formulation for the integral models of `RationalBorelModel`. The file states these properties without proving them.

Source `casselman-1980-unramified-principal-series-spherical-function`, SHA-256 `60da50f9b423c9dec869196e01eefaf3c1745522795bdb0f0e3042db48c21cc1`.
