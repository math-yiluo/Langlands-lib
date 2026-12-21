# The twisted group over the integers of a local field and its integral data

This module collects the integral ingredients of the local model: the twisted torus and
twisted pinned group over a base `X` together with the torus inclusion, the coefficient field
used over the integers `𝒪[F]` of a local field `F` of characteristic `p`, the integral model
given by a smooth affine group over `𝒪[F]`, and the transport of root-datum identifications
from the universe copy of a based datum back to the datum itself.

## Contents

- `exists_twistData D f ρ`: for a based datum `D` with all types in one universe, a scheme
  `f : X ⟶ Spec k` over a field and an étale torsor `ρ` under the automorphisms of `D` fixing
  the base, there are a twisted torus `B` (along `torusAction D f`), a twisted pinned group
  `H : PinnedForm D f ρ` and a homomorphism `j : B.bundle ⟶ H.bundle` such that `B` is affine
  over `X`, `H` is reductive over `X`, and in every frame `j` is the base-changed split torus
  inclusion. The torus and group come from `exists_torusTwist` and
  `PinnedForm.exists_of_descent`, reductivity from `pinnedForm` (relative quasi-splitness of
  pinned forms), and `j` from `exists_torusMap`.
- `charP_integers F p`: if `F` has characteristic `p`, so does `𝒪[F]`, since `𝒪[F] → F` is
  injective.
- `primeFieldMap F p : ULift (ZMod p) →+* 𝒪[F]` is the canonical map from the prime field,
  lifted to the universe of `F`, and `primeFieldBase F p` the corresponding morphism
  `Spec 𝒪[F] ⟶ Spec (ULift (ZMod p))`. It is the structure morphism along which the split
  pinned group over the prime field is extended to `𝒪[F]`.
- `integralModel H`: a smooth affine group scheme `H` over `𝒪[F]` is an integral model, in the
  sense of `IntegralModel`, of its generic fibre, with the identity as generic identification;
  flatness and finite type follow from smoothness. `integralModel_isSmooth` records that this
  model is smooth.
- `copy_transport σ B hB τ P act weight' index' root' pairing' action'`: let `σ` be an action
  on `D` preserving the base `B`, and let a root datum `P` be identified with the copy
  `copy D B` (a weight isomorphism `weight'`, an index bijection `index'`, matching roots and
  pairings) so that some action `act` of a group `Γ'` corresponds, through a map
  `τ : Γ' → Γ`, to the action `copyAction σ B hB` on the copy. Composing with the
  identification `toCopy D B` of `D` with its copy gives the same kind of identification of
  `P` with `D`, under which `act` corresponds to `σ ∘ τ`. Roots match because equivalences of
  root data carry roots to roots, pairings because they preserve the pairing with coroots
  (`RootPairing.Equiv.coroot'_weightEquiv`), and the actions by `copyAction_weightEquiv`.
