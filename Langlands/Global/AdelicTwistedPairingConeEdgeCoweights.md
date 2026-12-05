# Chamber coweights and the cone edges of the twisted pairing

Let `R ⊆ Q` be standard parabolics, with simple-root sets `SR ⊆ SQ ⊆ Δ₀`. Write `u_j` for
`coneEdge` of the `R`-term of `I_Q` and `v` for `splitCoordinateVector`.
`coneEdge_mixed_coordinate` applies `mixed_coneEquiv` to compute the mixed coordinates of
`u_j` as `−e_j`. The coordinate at a simple root `α` outside `SR` is `α(v(u_j))` for
`α ∈ SQ` and the original coroot coordinate `u_j(α)` for `α ∉ SQ`.

- For `j ∈ SQ`, these coroot coordinates force `v(u_j)` to lie in the span of the coroots of
  `SQ`. The split-coordinate map puts it in `𝔞_R`, and the projection along that coroot span
  sends it to zero in `𝔞_Q`. The evaluations of `−v(u_j)` on `SQ ∖ SR` are the Kronecker delta
  at `j`. This proves `neg_splitCoordinateVector_coneEdge_coweight`.
- For `j ∉ SQ`, the root evaluations on `SQ ∖ SR` vanish, as do the evaluations on `SR`. The
  vector therefore lies in `𝔞_Q`, where the level projection is the identity. This proves
  `levelProjection_splitCoordinateVector_coneEdge_eq_self`.

On any split-coordinate vector with zero `𝔞_Q` projection,
`twistedPairingConeExponent_zero_eq_relativeTruncatedInnerProductExponent` identifies the cone exponent at
twist zero with the paired relative exponent `λ + conj λ' − 2ρ_R`. The proof uses
`relativeSplitVector_coneIndex` for the split logarithm and `nestedExponentPairing` for the
self-restriction of the labels. The subtraction of the `𝔞_Q` component disappears on this vector.

These are coordinate identities for the denominators of the twisted integral in Lapid 2011,
*On Arthur's asymptotic inner product formula of truncated Eisenstein series*, §5.2, pp. 320–321.
They relate the edge denominators from the cone evaluation to the coweight test in the proof of
Proposition 5 (§6, p. 323), whose sign step is Lemma 6 (§6, p. 322).
