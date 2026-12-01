# Local components of Clozel's involution

Let `θ = divisionAdelicInvolution D` be Clozel's involution of `G(𝔸_E)`,
`G = divisionGroup (E := E) (A := A)`, and `c = cmConjugation E₀ E`. This
module shows that `θ` is a product of local isomorphisms
`θ_p : G(E_{c(p)}) ≃* G(E_p)` exchanging conjugate places, and that it carries
the copy of `G(E_{c(p)})` in `G(𝔸_E)` onto the copy of `G(E_p)`. This is the
first step of Clozel's proof of Corollary 3.4 (Clozel 1991, p. 108): the
involution sends the factor at a place to the factor at the conjugate place.

## Declarations

- `conjFinitePlace E₀ p` is the finite place `finitePlaceEquiv c p`, the
  pullback of `p` along `c` (`Langlands.Global.AdelicFunctoriality`).
  `conjInfinitePlace E₀ w` is the infinite place `infinitePlaceEquiv c w`.
  The completion isomorphisms `finiteCompletionEquiv c p : E_{c(p)} ≃+* E_p`
  and `infiniteCompletionEquiv c w : E_{c(w)} ≃+* E_w` are compatible with
  `semilinearInvolution D` (`isConjCompatible_finiteCompletionEquiv`,
  `isConjCompatible_infiniteCompletionEquiv`): they extend `c`.
- `divisionLocalInvolution D p : G(E_{c(p)}) ≃* G(E_p)` is the `pointsEquiv`
  of `semilinearInvolution D` for `finiteCompletionEquiv c p`; on units of
  `E_{c(p)} ⊗_E A` it is `u ↦ Ψ_p(u⁻¹)`, with `Ψ_p(y ⊗ a) = c_p(y) ⊗ σ(a)`.
  `divisionInfiniteLocalInvolution D w` is the analogue at an infinite place.
- `atPlace_divisionAdelicInvolution_finite` and `_infinite`: the
  `p`-component of `θ x` is `θ_p` applied to the `c(p)`-component of `x`, and
  likewise at infinite places. Both are naturality of `pointsEquiv`
  (`affinePointMap_pointsEquiv`) for the projections `𝔸_E → E_{c(p)}` and
  `𝔸_E → E_p`, which intertwine the conjugation of the adeles with
  `finiteCompletionEquiv c p` (by the construction of `adeleEquiv`), together
  with `divisionAdelicInvolution_eq`.
- `divisionAdelicInvolution_ofPlace`:
  `θ (ofPlace (c(p)) g) = ofPlace p (θ_p g)` for `g ∈ G(E_{c(p)})`, where
  `ofPlace` is the inclusion `AdelicGroupPoints.ofPlace` of a local factor.
  The two sides are compared componentwise (`AdelicGroupPoints.ext_atPlace`):
  at `p` both are `θ_p g`; at a finite place `p' ≠ p` the component of the left
  side is `θ_{p'}` of the `c(p')`-component of `ofPlace (c(p)) g`, which is `1`
  because `c(p') ≠ c(p)`; at infinite places both are `1`.
- `divisionAdelicInvolution_comp_ofPlace` is the same identity of monoid
  homomorphisms `G(E_{c(p)}) → G(𝔸_E)`.

The module sets the elaboration option
`backward.isDefEq.respectTransparency false`; it affects elaboration only,
not the statements.
