# Integral quadratic norm equations at almost all finite places

Let \(L/K\) be an extension of number fields, \(d\in K^\times\) and
\(b\in L^\times\). The theorem `exists_eventually_quadraticNorm_finiteAdele`
constructs two elements of \(\mathbb A_{K,f}\otimes_K L\) whose evaluations
solve \(X_v^2-dY_v^2=1\otimes b\) at almost every finite place \(v\) of \(K\).

At each place \(w\) of \(L\) where \(2,d,b\) are units, the binary norm equation
has a solution in the ring of integers of \(L_w\). The proof retains the integral
witnesses of the argument underlying `Landherr.exists_sq_sub_mul_sq_of_units`.
First solve the equation over the finite residue field. One coordinate is
nonzero there because the target is a unit. The derivative in that coordinate
is a unit, so Hensel's lemma lifts it with the other coordinate held fixed.
[Binary norm equations at a finite completion](../Algebra/CentralSimple/LandherrHensel.md)

Use zero coordinates at the finitely many remaining places and assemble the
two families into \(\mathbb A_{L,f}\). The finite-adele tensor equivalence
then gives the two elements over \(\mathbb A_{K,f}\). At a place of \(K\)
below only good places of \(L\), the completed tensor comparison checks
the norm equation factor by factor. Only finitely many places of \(K\) lie
below a bad place.
