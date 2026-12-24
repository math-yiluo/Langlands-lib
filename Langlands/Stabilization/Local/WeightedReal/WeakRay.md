# Weak meromorphic families on imaginary lines

`WeakRayStatement` gives an analytic criterion for the meromorphic values
on rays in `HasRayValues`. It is a consequence of the weak holomorphy
and local quotient definitions of `Analysis.Meromorphic.AnalyticSystems`,
the Cauchy integral formula and the identity theorem on a totally real
slice. The application is to the chamber operators of Waldspurger, *La
formule des traces locale tordue*, §2.7, acting on a single smooth vector.

For a complex Banach space \(V\), a curve \(h:\mathbb C\to V\) is analytic
in norm at zero if every continuous complex linear functional applied to
it is holomorphic on the same open neighborhood of zero.

Let \(F:\mathbb C^n\to V\) be meromorphic on the domain \(U\) in the sense
of `IsMeromorphicOn`. Thus it is weakly holomorphic on an open dense set
and has local presentations by a weakly holomorphic numerator and a
nontrivial holomorphic scalar denominator. Assume `HasLocalDivisor U`,
meaning that near zero the complement of \(U\) lies in the zero set of a
holomorphic function that is nonzero somewhere on its connected open
neighborhood. This allows, for example, the exclusion of finitely many
proper hyperplanes through zero.

There exists an open dense set of \(\xi\in\mathbb R^n\) such that
\(it\xi\in U\) for all sufficiently small nonzero real \(t\) and
\(t\mapsto F(it\xi)\) is meromorphic at zero in the real one-variable,
norm-valued sense `MeromorphicAt`. The notation `realSlice 0` includes
the factor \(i\). No common order of poles or common radius for different
directions is asserted. The value assigned to \(F\) at the base point
when it lies outside \(U\) need not be the value of a continuation.
