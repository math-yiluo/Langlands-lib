# Exact normalization of the inducing component on a cyclic-induction fibre

Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)* (1995), §8.7, printed p. 175, identifies the distinguished local
component of the inducing cusp with the prescribed representation. This
normalization implements that step for a cuspidal realization `T` over a
number field `L` with compact adèle quotient and a cuspidal spectral
presentation `P`. It assumes that `T` has unitary central character and
that every finite component of `P` is irreducible and admissible. At the
finite place `w`, the component of `P` is assumed equivalent to the transport
of `τ` through `θ : E ≃+* L_w`, twisted by `η ∘ det` for a unitary unramified
character `η` of `L_wˣ`.

The inverse of the local twist is trivial on units of normalized absolute
value one. `exists_normPower_finiteComponent_eq` realizes it as the
distinguished component of an imaginary power of the idelic norm.
The determinant twist by that global character cancels the local twist via
`heckeTwistAtCompletionEquiv`. The determinant twist preserves the unitarity
of the central character and the irreducibility and admissibility of every
finite component.
Pulling its distinguished component back through the given ring isomorphism
recovers the prescribed representation.
