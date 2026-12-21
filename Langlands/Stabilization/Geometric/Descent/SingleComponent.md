# One component in a global $K$-group

This specializes the frame and local product constructions of
Arthur, *A stable trace formula I*, §4, pp. 51–53, as formulated in
`Geometric.Frame` and `Geometric.LocalProduct`.

For a simply connected semisimple group, `ofSimplyConnected` uses the
group itself for its derived subgroup and for the simply connected cover.
Perfectness identifies the derived subgroup. Every central isogeny onto
this group from a semisimple group is invertible, so its inverse gives
the unique factorization required for the identity cover.

For any component $C$, take the family indexed by `Unit`. The identity
isomorphisms and constant unit cochains define a frame. `multiple`
includes its entire inner class. For **every** frame, the composition
law with all three indices equal gives
\[
 u_{ii}(\sigma)=\psi_{ii,\mathrm{sc}}(u_{ii}(\sigma))\,u_{ii}(\sigma).
\]
Right cancellation and injectivity of the isomorphism give
$u_{ii}(\sigma)=1$. Consequently `isK_iff` says that the one-component
family satisfies the $K$-condition exactly when every locally constant
Galois cocycle in $C_{\mathrm{sc}}$ maps to the trivial class in $C.G$.
The forward implication uses the identity frame. Conversely, the diagonal
calculation applies to every frame in the class, and the unique index
represents every projected cocycle by the assumed triviality.

`localization` uses given maps of closures and component isomorphisms.
Compatibility of the identity frames follows from preservation of units.
For a number field the adelic model in `product` is the base change of
the original component to the adele ring. The local fibres use the
comparison between direct base change and base change through the adeles.
To prove `injective_atPlace`, undo the component isomorphisms and
coefficient equivalences, then apply separation of affine adelic points
by all place projections.

`global` assumes the trivial image condition globally and at each
place, the localizations just described, and compact open subgroups at
the finite places with the restricted product property. It uses the
identity on the adelic model for the product identification. The index
conditions hold because every local and global index type is a singleton.
