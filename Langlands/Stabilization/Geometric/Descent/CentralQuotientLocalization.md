# Localization of the quotient family

The central quotient used in Arthur, *A stable trace formula II. Global
descent formulas*, §1, pp. 11–13, has local models over the completions.
`QuotientFrame.localization` derives their comparison with the global
quotient from a localization of multiple groups and a compatible
identification of the induced central tori. The argument works over an
extension of characteristic zero fields. `localFamily` and `localizationAt`
specialize it to the local data of a `GlobalCentralTorus`.

On a component the base change of the quotient map is again an fppf
quotient by the base changed torus. The original localization isomorphism
identifies the two kernels, so uniqueness of the quotient supplies the
comparison isomorphism. Its square with the projections gives both the
required lift from the unchanged simply connected cover and `forget_map`
on test points. The specialization of the square is `localizationAt_map`.

To verify the frame identity for a local quotient point, pull back along
an epimorphism on which the point lifts. Forgetting the field extension
preserves the epimorphism. Naturality in the test scheme, `forget_map`,
and the action of the descended frame on projected points reduce the
identity to compatibility upstairs. The index map, algebraic closure map,
and compatibility for the cochains are inherited directly.
