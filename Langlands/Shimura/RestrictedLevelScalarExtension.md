# Scalar extension of restricted level colimits

For an extension of fields \(k\to L\), `extensionUsingAlgebra` forms the
usual tensor products using the given `Algebra k L` instance. It equals
`ModuleCat.extendScalars (algebraMap k L)`. Extension of scalars preserves
colimits by its adjunction with restriction of scalars. Thus
`colimitScalarExtensionIso` compares the scalar extension of the restricted
level colimit with the colimit of the scalar-extended level modules.

The inverse comparison takes the leg at each extended level to extension of
the original leg. On these legs the translate maps are given by pullback
along the conjugation transporters. These formulas show that the colimit
comparison intertwines the translate maps. On level-trivial presheaves this
gives `colimitScalarExtensionRepresentationEquiv` for the resulting smooth
representations.

For `fixedVectorComparison_scalarExtension_iff`, give the two module
presheaves a trivial commuting action and use the fixed-leg criterion for
the comparison. The colimit intertwiner and the scalar extension isomorphism
for fixed vectors identify the extended fixed leg with the tensor extension
of the original fixed leg. The equality is checked on pure tensors by the
colimit leg formula. Faithful flatness of a field extension preserves and
reflects bijectivity of this map.
