# Isomorphisms from the rational Aubert dual relation

For a rational realization `D`, the relation `D.IsAubertDual π σ` uses
finite-length classes in the group of the chart. The signed class formula
for the sharp functor on the chosen series gives the same class there,
with the same sign. Cancelling the sign gives equality of the class of the
transported `σ` and the class of the sharp object. Since the latter is
irreducible, detection by its class gives an actual isomorphism.

The support comparison `rationalAubertIsoSharp` identifies the assembled
functor with that sharp object. Transport back along the inverse continuous
isomorphism and compose with the pullback counit to get
`iso_of_isAubertDual` on smooth representations. Passing to the full
subcategory of finite-length objects gives `aubertActionIso`.

`packetModelIso` specializes to the representatives of packet labels when
every element belongs to the identity component. `restrictObjIso` takes a
rational dual relation on restrictions along a homomorphism and gives the
isomorphism in the direction of `AubertModel.ι`. These choices of
isomorphisms on individual objects use the irreducible case of the
construction of the Aubert functor in AGIKMS, Appendix B, §§B.1–2. No
naturality of a choice of representatives or of their isomorphisms is
asserted here.
