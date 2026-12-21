# Assembling the ambient group from the twisted group over the integers

Let `F` be a non-archimedean local field with separable closure `K`, `π` an unramified
quotient of its Galois group onto a finite group `Γ`, and `σ : Γ →* D.datum.Aut` an action on a
based datum `D` that preserves a base `B`. The module assembles an `Ambient F π σ`: a
connected reductive group over `F` with a smooth integral model whose special fibre is
connected reductive, an integral torus that is maximal in the special fibre and split maximal
over `K`, a root datum over `K` identified with `D`, and Galois action on characters equal to
`σ ∘ π`.

## Contents

- `exists_ambient_of_frames`: the input is a twisted torus `Bt` and a twisted pinned group
  `H` of the copy `copy D B` over `𝒪[F]`, for an étale torsor `P` under the automorphisms of
  the copy fixing its base, with the descended torus inclusion `j` characterized in every
  frame, `Bt` affine and `H` reductive over `𝒪[F]`. It is assumed in addition that the base
  change of `j` to the residue field is a maximal torus, that the base change of the torus to
  `K` is split and its inclusion a maximal torus, and that over `K` the torus carries a
  reduced root datum of the base-changed inclusion, identified with the copy so that the
  Galois action on characters is `copyAction σ B hB ∘ π`. Then an `Ambient F π σ` exists.

  The group is the generic fibre of `H` with the integral model `integralModel H` (generic
  identification the identity); it is connected reductive over `F` and its special fibre is
  connected reductive over the residue field because `H` is reductive over `𝒪[F]`
  (`IsReductive.isConnectedReductive_algebraMap`). The integral torus is `twistedTorus Bt`; it
  is a torus by `isTorus_twist`, `j` is a closed subgroup by `isClosedSubgroup_torusMap`, and
  its generic fibre is affine because affineness is stable under base change. The
  identification of the root datum with the copy is turned into an identification with `D`
  by `copy_transport`. Since the generic identification is the identity, the base-changed
  inclusion composed with it is the base-changed inclusion itself.
