# The prescribed-place centralizer comparisons

`SimilitudeRealizedLocalComparison.baseCentralizer` and `upperCentralizer` restrict the realization maps to ordinary and twisted centralizers. The first uses the identification of an ordinary centralizer with the stabilizer for the identity twist. Both send a centralizer element to the image of its underlying group element.

## Compatibility with geometric transport

For the comparison constructed from the prescribed realization, `realized_baseCentralizer_transport` and `realized_upperCentralizer_transport` show that the geometric centralizer maps commute with the matrix centralizer maps. In the twisted case the two elements to be compared upstairs are the image under base change of the parameter and the ordered norm of the twisted representative.

The proof uses the simultaneous intertwining criterion from `SimilitudeRealizedIntertwiner` on the pair formed by the parameter and one centralizer element. The given geometric conjugator yields an ambient matrix conjugator for this pair. Any two matrix conjugators of the parameter differ by an element of its ambient centralizer. Regular semisimplicity makes that centralizer commutative, so both conjugators agree on the second element. In the upper group regularity and commutation follow by base change. Injectivity of the matrix projection identifies the actual elements of the centralizers.

## Centralizer measures

Assume that the ordinary reference measure pushes forward to the measure at the realized parameter. For representatives satisfying the corresponding geometric measure transport predicates, `realized_ordinaryCentralizer_map` and `realized_twistedCentralizer_map` identify the pushforwards of the centralizer measures of `SimilitudeRegularFibreMeasures` with the given local measures. This follows by composing measure maps around the two commutative squares. The same ordinary reference serves for both identities.
