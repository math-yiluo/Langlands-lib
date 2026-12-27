# The class of the tensor unit

For the degree-lowering maps of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§7.4.6–7.4.9, one wants the action of a lifted class to
agree with the action obtained by inserting a shifted tensor unit. The
unshifted calculation is the left unit law for the cohomology pairing.
The two versions below use the monoidal and homological hypotheses of
`CapCycles` and `CapDerived` respectively.

On cochain complexes `CapCycles.unitClass` identifies the tensor unit of
the underlying category with the degree-zero cohomology of the unit
complex. `CapCycles.product_unit` says that pairing this class with
$H^m(K)$ gives the map induced by the inverse left unitor
$K\to\mathbf{1}\otimes K$. On cocycles, the component formula for the
inverse unitor is precisely the inclusion of the bidegree $(0,m)$ after
inserting the unit. Precomposing with the epimorphism onto cohomology
then gives the result.

`CapDerived.unitClass` takes the class of the canonical isomorphism from
the tensor unit placed in degree zero to the derived tensor unit.
Its inverse is the unit comparison of the localization functor $Q$. The
single-object cohomology formula therefore identifies the image of this
class in the cochain model with `CapCycles.unitClass`.

`CapDerived.product_unit` proves the corresponding left unit law for every
derived object $A$. Choose an isomorphism $A\to QK$. Lax monoidal left
unitality makes the comparison from $\mathbf{1}\otimes A$ to
$Q(\mathbf{1}\otimes K)$ an isomorphism. After composing with its map on
cohomology, the defining identity for `CapDerived.product` reduces the
claim to the cochain unit law.
