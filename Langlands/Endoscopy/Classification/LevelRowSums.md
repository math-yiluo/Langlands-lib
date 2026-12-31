# A finite row expansion of one transferred Hecke class

`LevelRows` is a finite summation criterion for the component of a Hecke form. It is derived from the grouping law `HeckeSpectrum.Expands.group` and the definition of `HeckeParameter.form`. It allows a signed or complex contribution from each row.

For a map $q:I\to Q$, a class $c$, and a finitely supported coefficient function $u$ on $I$, take a finite set of labels mapping to $c$ that contains all the nonzero coefficients in this fibre. The set can contain labels whose total contribution cancels. Each nonzero row is assigned to one label in the set. A zero row can also be left unassigned. The required equality at each displayed label identifies its coefficient with the sum of the assigned rows.

`grouped` expands the value of `Finsupp.mapDomain` at $c$ as a sum over the displayed set. Substitute the individual coefficient equalities and exchange the finite sums. Each nonzero row contributes exactly once and the zero rows make no contribution.

In `form` the labels are the eigenvalue families at the specified level, and the map takes their classes and then applies the transfer to the ambient classes. The level expansion at the parameter radius identifies the global coefficients with the grouping by class. Composition of the two groupings and `grouped` evaluate the ambient form as the sum of the rows. The expansion and the separate coefficient equalities are inputs.
