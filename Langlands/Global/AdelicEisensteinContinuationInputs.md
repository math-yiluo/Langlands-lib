# Eisenstein continuation from induced equations and continuous cuspidal projections

`eisensteinCuspidalTestSystem_of_continuousCuspidalProjection` constructs the cuspidal test
system from `ContinuousCuspidalProjectionExistenceStatement`. The reproducing kernel
upgrades each continuous cuspidal projection to an automorphic projection with the same
Levi pairings. Constant-term automorphy, cuspidal vanishing and the finite exponent
decomposition then give the projection decomposition for nested constant terms.

Levi center restriction gives arithmetic Harish-Chandra finiteness and its parabolic
form. The latter supplies the finite exponent decomposition and the uniform cuspidal
expansion of the convergent series. The proof uses `parameterTwistAutomorphy` for
automorphy of parameter twists and applies it to deduce automorphy of the regular
Eisenstein series. [Automorphy of twists](AdelicParameterTwistAutomorphy.md)

The boundedness criterion for cuspidal exponents supplies the ascent step used for
leading cuspidal injectivity. Together these results give regular uniqueness and the
cuspidal test system for the parabolic and compact of the continuation statement.

`EisensteinMeromorphicContinuationFromProjectionsStatement` states that the induced
Harish-Chandra equations and continuous cuspidal projections imply meromorphic
continuation in the uniform-growth Fréchet spaces.
`eisensteinMeromorphicContinuation_of_induced_of_continuousCuspidalProjection` proves
this implication by passing the induced equations and the constructed cuspidal tests
to `eisensteinMeromorphicContinuation_of_induced_of_cuspidalTests`.

The composition follows Bernstein–Lapid, *On the meromorphic continuation of Eisenstein
series*, J. Amer. Math. Soc. 37 (2024), §6.2, Theorem 6.3, Corollary 6.4, Corollary 6.10 and
§§8.3–8.6 and Theorem 2.3(1). The registered journal PDF is
`bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`, SHA-256
`6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
