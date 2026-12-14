# Vanishing at the second auxiliary place

`kpTraceExceptionalZero k n f` asks for the orbital integral of the local test $f$ to vanish at the base change of each regular semisimple rational element $x$ for which $x^n$ fails to be regular elliptic over $k$. Vanishing is required with respect to every regular right invariant measure on the local centralizer quotient.

`KPComparisonPair.exceptionalZero` proves this for the linear central average at the second auxiliary place, given a character with matching orbital integrals. There are two cases.

* A locally nonelliptic element contributes zero by `HasVanishingNonEllipticOrbitalIntegrals.glCentralAverage`.
* For a locally elliptic element, regular semisimplicity of its local power would imply ellipticity of that power and hence irreducibility of its characteristic polynomial over the ground field. Thus the power is singular locally. `kpTrace_singular_power` gives vanishing by a small shift, matching at regular powers and the regular support of the covering test.

`kpFinitePlace_exceptionalZero` specializes this argument to the twisted finite place cocycle. It derives continuity of the scalar character from smoothness and nontriviality of the representation. Triviality on the roots of unity and the specified Steinberg defect values supply a compatible covering character by `exists_kpFinitePlace_centerCharacter_matching`. The resulting linear vanishing is independent of that choice.

At either auxiliary place `KPComparisonPair.coverAverage_zero` also deduces vanishing for the covering central average at the star image of a nonelliptic element with regular semisimple power. It uses the matching equality for the chosen character and positivity of the Weyl discriminant factor at that power.
