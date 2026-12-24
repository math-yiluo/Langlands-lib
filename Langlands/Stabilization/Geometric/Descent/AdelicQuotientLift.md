# Adelic lifting for a quotient by an induced torus

`CentralQuotient.adelic_surjective` proves surjectivity of the map on
adelic points for the central quotients used in Arthur, *A stable trace
formula II. Global descent formulas*, §1, pp. 11–13. It gives a lift over
the adele ring itself, so the lift satisfies the adelic restriction.

`QuotientLift.exists_lift` is a pointwise version of the cocycle argument
for sections in `GroupScheme.RelativeUnipotent.AffineCocycle.exists_section`.
For an fppf quotient with a monomorphic kernel inclusion, pull the quotient
map back along the given point. This defines `QuotientLift.cover` with a
tautological lift `QuotientLift.point`. Two restrictions of the lift have
equal projections, so their ratio defines a cocycle of the base changed
kernel. When this cocycle is trivial, the left correction by the inverse
of the trivializing cochain makes the two restrictions agree. Effective
epimorphic descent gives a section over the original test scheme. Checking
its projection on the cover proves it lifts the prescribed point.

In the adelic application affineness of the groups gives an affine
projection and hence an affine cover after pullback. The quotient
hypotheses give flatness and surjectivity. `AdelicInduced.isTrivial`
provides the trivialization on exactly this cover.
