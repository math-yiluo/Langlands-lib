# The weighted and unweighted values of the c-family

`weightedCValueRelation` proves `WeightedCValueRelationStatement` for the common source
normalization and every Weyl index `s`. For a unitary twist `χ`, a weighted extension `E`,
and an unweighted extension `C` regular at `χ`, it gives the equality of linear maps on the
compact pictures

`lowerPlancherelWeight … (PM s) (sω) • E.unitaryValue χ = Wπ ω • C.value`,

where `ω = π ⊗ χ` and `sω = lowerOrbitMap … ω`. The upper weight is
`standardLeviPlancherelWeight` with the fields of `PG`. The equality also holds at the zeros
of the two weights.

## Proof

`exists_standardDensity_presentation` reads the upper density as a fraction `MG/DG` at the
restricted unitary character, using `exists_packageWeight_presentation`. It transports the
fraction to the standard Levi parameters `X = X(M_I(F))` by `regularFunctionTransport`.
`exists_lowerDensity_presentation` uses the reduced fraction of the lower density and transports
it to `X` by `lowerParameterIso`. Regularity of the lower density at the restricted unitary
character gives a nonzero denominator there. The fraction `MM/DM` on `X` evaluates at `χ` to
the lower weight at the conjugate character.

On the interior of `cWeightedDomain`, the defining weighted map is the unweighted map scaled
by `µ^G(w) µ^{M'}(sw)⁻¹`. For each upper compact vector `v`, `weightedValue_cleared_interior`
uses the two clearing identities and the two presentations to prove

`(DG DM · C.den · DG · MM)(w) • E.numerator w v − (DG DM · E.den · MG · DM)(w) • C.numerator w v = 0`.

The common factor `DG DM` makes both terms vanish at zeros of either density denominator.
`leviPolynomial_eq_zero_of_isOpen` extends this polynomial identity from the nonempty open
interior to `X` in `weightedValue_cleared`. At `χ`, both density denominators and both
continuation denominators are nonzero. Cancelling them gives the relation for all `v`, hence
for the two linear maps. The published orbit weight formulas identify the scalar values with
the upper weight at `ω` and the lower weight at `sω`.

`exists_reducedFraction_regularAt` presents a rational function on the unramified characters
of a connected reductive group as a quotient of regular functions. Regularity at a point is
equivalent to nonvanishing of the reduced denominator there, and the numerator is nonzero
precisely when the function is nonzero. This fraction presentation is also used to pass from
weighted extensions to unweighted values on a dense set.

The scalar relation is from J.-L. Waldspurger, *La formule de Plancherel pour les groupes
p-adiques, d’après Harish-Chandra*, V.2 and Lemma V.2.1, printed p. 292, and Corollary V.2.3,
printed p. 294. The two fraction presentations and the polynomial identity argument give
its evaluation at the chosen unitary twist.
