# Adjoint stability of orbital matching

`kpOrbitalAdjoint` sends a complex test $f$ to the function
$g\mapsto\overline{f(g^{-1})}$. This is an involution. Its definition on
functions allows the same operation on a group and its central extension.
The following consequences of the definitions in `KPHeckeIntegralStatement`
and `KPMatchedLiftTrace` apply to adjoint letters of a spherical Hecke word.

`KPHeckeIntegralIdentity.adjoint` transfers matching at the inverse pair
$(x^{-1},\delta^{-1})$ to matching of the adjoint tests at $(x,\delta)$.
The two centralizers are equal. Transport across this equality preserves
regularity and right invariance of the quotient measure and identifies the
chosen representatives. Thus inversion of the covering conjugate gives the
covering integral of the inverted test. The ordinary side follows from
`BaseChange.orbitalIntegral_inv`. The Weyl factors are real and invariant
under inversion by `BaseChange.weylDiscriminant_inv_eq`, so complex conjugation
of the integral identity gives the result.

`kpTwistedStarMap_inv_of_odd` uses that for odd $n$ both corrections in the
star map are trivial. The determinant exponent is divisible by $n$, and
`pow_eq_kpNthPowerLift` allows the inverse lift to compute the power of the
inverse. Thus inversion commutes with the star map.

For a nonarchimedean local field of characteristic zero and odd $n$,
`KPStarOrbitalMatch.adjoint` now follows by applying the preceding identity
to the inverse class. Regular semisimplicity of the power is preserved under
inversion by `BaseChange.isRegularSemisimple_inv`.
