# Harris CM classes at the identity of a field spectrum

`cmConnectedFieldTest` admits the actual spectrum of a field with its given
map to the CM field. The duality inputs to `admissibleCMBase_iff_dualGeometry`
are `relativeDualSchemeExistence` and `relativeDualSchemeGeometry`.

For an algebraically closed test field, `cmFieldIdentityClassTower` uses the
normalized rational-isogeny class tower at the identity geometric point.
`cmFieldTestClassTowerIso` first uses the connected-component comparison for
the field spectrum and then evaluates the connected tower at that point.
Both comparisons are natural in the complete Harris transporter category.
The monodromy group of the identity test is subsingleton by
`fundamentalGroup_identity_subsingleton`, so every Weil-compatible right
level orbit is fixed by monodromy there.

The component and geometric-point conventions specialize Harris and Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties*, §III.1,
printed pp. 90–91 (PDF pp. 98–99). Those pages define the classes on a
connected test via a geometric point and then take the product over connected
components for an arbitrary locally Noetherian test. Literature ID
`harris-taylor-2001-geometry-cohomology-simple-shimura`, SHA-256
`5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`.
