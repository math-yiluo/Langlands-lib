# Local components at conjugate places as inverse-transpose twists

Let `E` be a CM field with complex conjugation `c = fieldConj E` and compact
adele quotient (`CompactSpace (AdeleQuotient E)`, the hypothesis under which
the Library defines `CuspidalSpectralPresentation`), and `π` a
conjugate self-dual cuspidal realization of `GL_{r+1}` over `E` with a
spectral presentation `P`. Let `p` be a finite place with conjugate place
`q = c(p)` (`finitePlaceEquiv (fieldConj E) p`), and assume that the local
components `π_p` and `π_q` of `P` are irreducible and that `π_q` is
admissible. Under these local conditions this module proves

`π_p ∘ α ≅ π_q ∘ ι`,

where `π_v = P.localComponent v`, `α = AdelicGLTransport.localEquiv (r + 1) c p :
GL_{r+1}(E_q) ≃ GL_{r+1}(E_p)` applies the completion isomorphism
`E_q ≃ E_p` induced by `c` entrywise, and `ι` is the inverse transpose
`g ↦ ᵗg⁻¹` (`GeneralLinear.inverseTranspose`). This is the local identity in
Clozel's proof of Corollary 3.4 (Clozel 1991, p. 108): the base-change
component at the conjugate place is the Galois conjugate, the representation
is self-dual, and the dual of a representation of `GL_n` is its transform by
`g ↦ ᵗg⁻¹`.

## Results (namespace `Langlands.Global.Harris`)

- `nonempty_equiv_inverseTranspose_of_pairing`: let `ρ` be an irreducible
  admissible and `σ` a smooth representation of `GL_{r+1}(E_q)`, and
  `b : W × V → ℂ` a bilinear pairing with `b (σ g w) (ρ g v) = b w v` that is
  nondegenerate on both sides. Then `σ ≅ ρ ∘ ι`. Proof:
  `smoothInvariantPairingDuality` identifies `σ` with the smooth
  contragredient of `ρ` (finite-place groups have compact open subgroups
  cofinal among open subgroups, `GeneralLinear.compactOpen_cofinal`), and the
  Gelfand–Kazhdan theorem `gelfandKazhdanContragredient` identifies that
  contragredient with `ρ ∘ ι`. The smoothness and admissibility hypotheses are
  transferred between the topology of `FiniteLocalGL` and the canonical
  `p`-adic topology by `FiniteAdelicGL.localGL_topology_eq`.
- `nonempty_equiv_localComponent_conjPlace`: for `S` with conjugate
  self-dual class (`S.isoClass.IsConjugateSelfDual`), if `π_p` and `π_q` are
  irreducible and `π_q` is admissible, then `π_p ∘ α ≅ π_q ∘ ι`. Proof: the
  conjugate self-duality gives a conjugate-invariant pairing `B` on the
  realization with injective flip. The local subspaces `π_p` and `π_q` lie in
  the realization (`localComponent_le` of the presentation). The published
  lemma `exists_conjPlace_localInvariantPairing` (module
  `Langlands.Global.Arithmetic.HarrisConjugateSelfDualSupercuspidalConjPlaceProof`)
  chooses an element `a` of the automorphic operator algebra lying in the
  local centralizer at `p` (so its operator commutes with the local group at
  `p`), applies it to the lift of `π_p` into the realization, and sets
  `b(y, x) = B(a · lift(y), lift(x))` for `y` in `π_p` and `x` in `π_q`.
  The choice of `a` (`exists_twist_ne_zero`) makes `b` nonzero, and `b` is
  invariant for `GL_{r+1}(E_q)` acting on `π_p` through `α` and on `π_q`
  directly. Since `π_p ∘ α` (irreducible because `π_p` is and `α` is a
  continuous isomorphism) and `π_q` are irreducible, the nonzero invariant
  pairing `b` is nondegenerate on both sides
  (`invariantPairing_left_nondegenerate`,
  `invariantPairing_right_nondegenerate`); `π_p ∘ α` is smooth because `α`
  is a continuous isomorphism. The previous result applies with `ρ = π_q`
  and `σ = π_p ∘ α`.

The second declaration sets `maxHeartbeats 1000000` for elaboration.
