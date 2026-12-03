# Hecke comparison along scalar extension of small-level presheaves

Let \(F\) be a level-trivial module presheaf over \(k\) on small levels and
let \(H\) be a level-trivial presheaf over \(L\) equipped with a commuting
action. Suppose that extending \(F\) from \(k\) to \(L\) gives a natural
isomorphism to the underlying presheaf of \(H\) on all transporters.
`towerFixedVectorComparison_of_scalarExtensionIso` descends the level
fixed-vector comparison from \(H\) to \(F\). Naturality first carries the
comparison to the scalar-extended presheaf, and faithful flatness then
reflects it into \(F\).

The scalar extension isomorphism for restricted level colimits, followed
by the natural isomorphism on their colimits, gives
`towerRepresentationBaseChangeEquivOfIso`. Both identifications commute
with translations, so their composite intertwines the ordinary finite
adelic action obtained using \(g\mapsto\operatorname{op}(g^{-1})\).
Its formula on a pure tensor from one level is the natural level
comparison followed by that level's colimit leg.

`towerFixedVectorsBaseChangeEquivOfIso` combines this representation
equivalence with scalar extension of fixed vectors. It commutes with
every double coset. For a finite source fixed-vector space,
`nontrivial_towerHeckeHom_iff_of_scalarExtensionIso` then applies scalar
extension of Hecke Hom to preserve and reflect occurrence.

When \(F\) has the level fixed-vector comparison, `levelModuleHeckeAction`
transports the Hecke module structure to its level module. The extended
level module maps by `levelModuleFixedVectorsBaseChangeEquivOfIso` to the
fixed vectors of the tower of \(H\). This map is compatible with every
double coset. If \(H\) has the level fixed-vector comparison, the map
agrees with the given natural comparison at that level followed by
`towerFixedLegEquiv` for \(H\).
