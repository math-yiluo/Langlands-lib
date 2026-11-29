# Quintic vanishing after extension to the solvable \(\{2,3\}\)-compositum

Over a totally complex number field \(K\), write \(C\) for the compositum
of finite solvable Galois subextensions of the separable closure of \(K\)
whose degrees have prime factors in \(\{2,3\}\).
`TypeE8QuinticVanishingAfterSolvableTwoThreeBaseChangeStatement` asks for
triviality after scalar extension of a cocycle over \(K\) on a degree-five
Galois cover for a quasi-split, simply connected, absolutely almost-simple
group of type \(E_8\). The scalar extension uses a common coefficient field
of degree five over \(C\) compatible with the coefficient field over \(K\).
`NumberFieldTotallyComplexTypeE8QuinticBaseChangeReductionStatement` combines
this premise with `NumberFieldTotallyComplexTypeE8QuadraticCubicStatement`
to give `NumberFieldTotallyComplexTypeE8QuinticStatement`.

Embed the coefficient field \(L\) into the separable closure of \(K\).
The compositum \(CL/C\) is Galois and has degree five by
`solvablePrimeClosureDegree`. Scalar extension comparison and faithfully
flat refinement give triviality on the pullback cover over \(C\).
The theorem
`isTrivial_of_solvablePrimeClosure_of_baseChangePullback_isTrivial`
descends triviality to \(K\) by passing through a finite Galois stage of
\(C\). The intermediate fields in the resulting solvable tower are
also totally complex number fields. The quadratic and cubic premise
applies at each step to the scalar extension of the original group,
using the transported Tits-index data.

`TypeE8QuinticVanishingOverSolvableTwoThreeClosureStatement` gives the
alternative premise of vanishing for all split, simply connected,
absolutely almost-simple groups of type \(E_8\) over \(C\) on degree-five
Galois covers. It implies the scalar extension premise since base change
preserves the required group properties, and `quasiSplitTypeE8Splitting`
gives a split maximal torus over \(C\). This gives
`NumberFieldTotallyComplexTypeE8QuinticReductionStatement`.

The construction implements the passage to the maximal solvable
\(\{2,3\}\)-extension and the prime-degree descent in Platonov and Rapinchuk,
*Algebraic Groups and Number Theory* (1994), §6.8, printed pp. 386–387.
