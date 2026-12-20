# Comparing the discriminants of labelled ordinary classes

Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §5.2, p. 1785, uses the determinant on the quotient
by the Lie centralizer. For the weighted integral of Halleck-Dubé, §16,
p. 150, we need its square-root absolute value in the ambient group.

Given an ordinary chart, `LocalLieFamily.OrdinaryChart.ambientTangent`
maps the split Cartan tangent of the Levi along the identification of
the two pinned tori. Compatibility of character lattices gives the same
toral coordinates. Each ordinary representative becomes conjugate to
this tangent in the ambient Lie algebra after extending scalars to the
separable closure. The proof transports the conjugator through the Levi
inclusion and uses naturality of the differential under base change.
The determinant formula in `ToralDeterminant` therefore gives the product
over all absolute roots, independently of the ordinary representative.

`LabelField.rootProduct_valuation` uses the common unquotiented label
to equate the valuations of the corresponding root values. The grading
on each tame field measures valuation with the base field normalization.
Adding these valuations gives the same value for both products. For
regular parameters the determinants are nonzero, so restriction to the
base fields gives equal integer orders. The common residue cardinality
then gives `LocalLieFamily.OrdinaryChart.discriminantFactor_eq` for
any two ordinary classes in the indicated stable classes. This argument
does not require integrality or a matching of their cohomology indices.
