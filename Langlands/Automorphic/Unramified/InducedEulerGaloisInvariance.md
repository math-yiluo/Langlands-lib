# Galois invariance of the induced Euler polynomial

Lemma 8.11 of Henniart and Herb, *Automorphic Induction for GL(n)
(over Local Nonarchimedean Fields)* (1995), printed p. 177, identifies the
cuspidal classes with a given family of restricted spherical traces with a
Galois orbit. The display at the top of printed p. 178 states invariance of
these traces under Galois conjugacy. `InducedEulerGaloisInvarianceStatement`
gives the corresponding equality of induced Euler polynomials for arbitrary
cuspidal presentations of the two classes at each place where all the
factors are defined.

The Lean proof pulls back one presentation along the inverse automorphism.
Its Euler factor at an actual place `w` is the original factor at the
pullback of `w` by the automorphism. This pullback permutes the places above
the base place and preserves their inertia degrees, so it leaves the
product with substitutions `X ↦ X ^ f(w|v)` unchanged. The transported
presentation and the comparison presentation carry the same cuspidal
class. `IsoClass.HasSpectralSystem.eigenvalues_eq` identifies their
individual Euler factors at every place used in the product.
The cofinite form follows because each exceptional set lies over only
finitely many base places.
