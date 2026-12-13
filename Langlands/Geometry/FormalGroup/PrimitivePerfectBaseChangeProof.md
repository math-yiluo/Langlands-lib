# Perfect-field base change for primitive Witt covectors

For a finite locally free commutative group scheme \(T\) of \(p\)-power
exponent over a perfect field \(k\) of characteristic \(p\), write
\(P_k(T)\) for the primitive full Witt covectors of its affine coordinate
algebra. For any extension of perfect fields \(K/k\),
`primitiveBaseChangeEquiv p k K T` gives a \(W(K)\)-linear equivalence
\[
 W(K)\otimes_{W(k)} P_k(T) \simeq P_K(T_K).
\]
The algebra structure on Witt vectors is induced by `WittVector.map`
for the given structure map \(k\to K\). This includes a Frobenius
structure map on the same field.

## Construction and bijectivity

`primitiveBaseChangeMap` extends the entries of a primitive covector,
transports through the coordinate bialgebra equivalence for the actual
pullback, and extends linearly over \(W(K)\). `LinearEquiv.ofBijective`
retains this forward map. At any position \(-j\), the entry of the image
of \(1\otimes x\) is `primitiveCoordinateEquiv p k K T` applied to
\(1\otimes x_{-j}\), by `primitiveBaseChangeEquiv_one_tmul_coeff`.
`primitiveBaseChangeEquiv_one_tmul_appTop` identifies this with the map on
global sections of the first pullback projection, expressed in affine
coordinates.

Additivity of pullback sends the equation \(p^n\mathrm{id}_T=0\) to
annihilation of the original primitives by \(p^n\). The coordinate
bialgebra is finite and cocommutative, so `primitiveExpansion_bijective`
applies. Its proof uses a field basis, allowing infinite families with
finite support at each position and a common nilpotent tail bound.
Ordinary tensor coordinates in Frobenius twists of the basis give
existence and uniqueness layer by layer. The primitive equation passes
to the components, and their zeroth entries detect zero, leaving only
finitely many nonzero components. Conversely every element of the
source tensor product has a finite Teichmüller expansion by the exponent
bound. Uniqueness proves injectivity. This argument also applies to
nonreduced coordinate algebras and transcendental field extensions.

## Compatibility

On \(1\otimes x\), Frobenius commutes with the comparison because
raising to the \(p\)-th power commutes with the coordinate map and
\((1\otimes a)^p=1\otimes a^p\). Verschiebung shifts the entry index by
one. Naturality follows entry by entry from the commutative square of
coordinate maps for an actual group homomorphism and its base change.
These are `primitiveBaseChangeEquiv_frobenius`,
`primitiveBaseChangeEquiv_verschiebung`, and
`primitiveBaseChangeEquiv_naturality`. `primitivePerfectBaseChange`
packages them with the same equivalence.

Demazure, *Lectures on p-divisible groups*, III, §7, Theorem (a),(d),
printed p. 69, gives the perfect-extension comparison in the reverse
orientation. For the covectors and primitive equation see Fontaine,
*Groupes p-divisibles sur les corps locaux*, Chapter II, §1.5,
Proposition 1.1, pp. 74–75 and Chapter III, §1.2, pp. 125–126.
See also III, §2.2, Proposition 2.2(i), pp. 134–135 for finite extensions,
and III, §5, Corollary 3 to Proposition 5.3, pp. 160–161 for comparison
of the finite-group functors. The proof here uses the direct expansion
argument above.
