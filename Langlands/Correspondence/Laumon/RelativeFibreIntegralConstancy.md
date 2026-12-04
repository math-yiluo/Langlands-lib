# Constancy of integrals in rational fibres

Let \(\ell\) be prime and \(k\) a field of prime characteristic
different from \(\ell\). Work over \(\operatorname{Spec} k\) with
separated finite-type schemes and bounded constructible complexes with
\(\overline{\mathbf Q}_{\ell}\) coefficients, represented in Lean by
`Profinite.padicAlgClRingObj ℓ`.

Pullback along a rational point of a \(k\)-scheme is left inverse to
pullback from \(\operatorname{Spec} k\) on endomorphisms of the coefficient
unit. The composition and identity isomorphisms for ordinary pullback
identify the composite functor with the identity. Commutativity of unit
endomorphisms identifies the conjugations through the unit isomorphisms.

On a preconnected scheme, every rational point detects equality of unit
endomorphisms. An injective left inverse is the inverse of the pullback
from the ground field. Thus the unit endomorphism induced by pullback
to a rational point is independent of that point. For a relative class
on a proper morphism, base change of relative integration expresses the
integral in a rational fibre as such a pullback.
