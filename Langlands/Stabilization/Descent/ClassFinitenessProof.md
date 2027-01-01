# Bounding the stable classes in VI.5.9

`Langlands.Stabilization.Descent.GeometricCoefficients.classFiniteness`
proves `ClassFinitenessStatement`. It gives the two bounds on semisimple
stable classes used in the proof of (1) in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VI.5.9 (p. 704).
The support of the coefficients and the induction in (1) lie outside
this statement.

Both bounds use local splitting. At an infinite place `stableSplitting`
applies through finiteness of the absolute Galois group, and at a finite
place it applies through the nonarchimedean local field structure.
`finite_above` restricts the resulting finite set of stable orbits in
`stableClassesInOrbit` to semisimple points. This accounts for every
stable class with a member in the given geometric orbit, since any such
member represents its class by symmetry and transitivity of stable
conjugacy (`orbit_eq`).

## The invariant branch

For each adelic invariant value that occurs, choose one representative
at \(V\). Separation places every other representative with that value
in its geometric orbit at each place. Thus `finite_atValue` bounds
the stable classes by a finite product of the local finite sets.

Let \(C\) be the compact set at \(V\). The compactness clause of
`GoodLevels` makes the product \(K^V\) of the outside level subgroups
compact. By continuity of the supplied invariant \(I\) and
`PrimitiveAdelicHeight.finite_inter_rational_range`, the set
\[
  I(C \times K^V) \cap \operatorname{im}(F^n \to \mathbb A_F^n)
\]
is finite. For a rational point integral up to conjugacy outside \(V\),
`represented` chooses local conjugates \(k_v \xi_v\) in the prescribed
cosets simultaneously. Pair \(k=(k_v)\) with a member of the stable
class in \(C\). Principality gives a value in the displayed intersection.
Taking the union of the finite sets of classes at these values proves
the first assertion.

In VI.2.1 (pp. 622–623) the local conjugacy class of a rational point
meets the compact set up to split central translation. Here the point
in \(C\) need only be stably conjugate to the rational projection.
`Invariants.principal` applies even when these two points belong to
different local conjugacy classes. Existence of the invariants is a
hypothesis.

## The endoscopic branch

For the correspondence of VI.5.1 (pp. 692–693), fix the endoscopic
stable class \(P\) and count original classes \(O\) with
\(P \in \mathtt{endoscopicClasses}\ D\ O\), as needed at the end of
VI.5.9 (1). This bound uses the given Weyl-compatible charts and needs
no hypotheses on levels or adelic invariants.

Fix one representative of the endoscopic stable class locally.
For every matching pair the target is geometrically conjugate to this
representative. `conj_endpoint` converts the geometric transporter into
a conjugator on points of the base change. Composing on the target side
of the diagram gives a witness to `NormChart.Related` for the fixed
representative. This geometric relation only requires the two conjugacy
equations, so there is no need to prove descent of the modified diagram.
If any source class occurs, choose a source point in
one such class. `normClass` and Weyl compatibility put all matching
source points in its geometric orbit. Apply `finite_above` again and
take the product over \(V\).
