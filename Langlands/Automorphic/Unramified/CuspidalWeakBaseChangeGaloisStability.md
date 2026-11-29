# Galois stability of a cuspidal weak base change from Euler rigidity

`CuspidalWeakBaseChangeGaloisStabilityStatement` assumes Euler
constituent recovery in the upper field universe. For an actual cuspidal
class over a number field and a cuspidal weak base change along a finite
extension, every automorphism of the upper field fixing the base field
stabilizes the upper cuspidal class. The adelic additive quotients of
both fields are assumed compact. The two field universes and the two
presentation universes are independent.

`cuspidalWeakBaseChange_eq_of_eulerConstituentRecovery` passes from
cuspidal classes to singleton isobaric data and applies
`IsWeakBaseChangeOf.unique_of_eulerConstituentRecovery`. Equality of
singleton isobaric data gives equality of the fixed-rank classes.
`cuspidalWeakBaseChangeGaloisStability` then applies
`isobaricWeakBaseChangeEquivariance` to the identity automorphism of
the base and the given automorphism of the upper field. The inverse
arithmetic pullback of the upper class is a weak base change of the
same lower class. Uniqueness gives the equality that expresses Galois
stability.

This is an internal consequence of arithmetic equivariance of the
cofinite Satake power relation and Euler constituent recovery. The
weak base change relation is Arthur–Clozel (1989), Chapter III, §1,
Definition 1.1, printed p. 199. The Lean theorem retains the Euler
constituent recovery premise explicitly.
