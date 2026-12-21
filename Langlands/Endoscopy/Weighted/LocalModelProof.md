# The local model of an unramified Levi subgroup

The module proves `localModelStatement`, whose type is the Library statement
`Langlands.Endoscopy.Weighted.LocalModelStatement π σ M p`: let `F` be a non-archimedean local
field of characteristic `p`, `π` an unramified quotient of its Galois group onto a finite group
`Γ`, `σ : Γ →* D.datum.Aut` an action on a based datum `D` and `M` a set of roots. If `p` divides
neither the order of the Weyl group of `D` nor the order of `Γ`, `M` is a Levi subset for `σ` and
it has Levi directions, then there is a `LocalLevi π σ M` whose ambient group and Levi subgroup
are quasi-split and which is integral.

## Proof

The Lean proof uses only the hypotheses on the Weyl group order and on the Levi directions;
the other two hypotheses of the statement are not needed by this construction.

1. A Levi direction gives a `σ`-invariant linear form `l` on the characters that vanishes on no
   root (`exists_regular_direction`), and its positive roots form a `σ`-stable base `B`
   (`exists_invariant_base`). So `σ` takes values in the automorphisms fixing `B`, and
   transported to the copy `copy D B` of `D` in the universe of `F` it gives the action
   `copyAction σ B hB`.
2. The unramified torsor of `copyAction σ B hB ∘ π` over `𝒪[F]` (`exists_unramifiedTorsor`)
   comes with a point `q` over `K` on which the Galois group acts through `copyAction σ B hB ∘ π`,
   and with a point over an extension of the residue field.
3. Twisting the split pinned group of the copy over the prime field `ZMod p`, base changed to
   `𝒪[F]` along `primeFieldBase F p`, by this torsor gives a twisted torus `Bt`, a twisted
   pinned group `H` reductive over `𝒪[F]`, and the descended torus inclusion `j`, described in
   every frame (`exists_twistData`).
4. Read through the frame `q` over `K`, `frame_generic` shows that the torus splits over `K`, is
   a maximal torus there, and carries a reduced root datum identified with the copy so that the
   Galois action on characters is `copyAction σ B hB ∘ π`. Read through the frame over the
   residue field extension, `frame_special` shows that `j` is a maximal torus in the special
   fibre.
5. With these facts `exists_ambient_of_frames` gives an `Ambient F π σ`, and `of_ambientData`
   turns it into the local Levi model with the required properties.

## Modules

The proof is assembled from the modules `LocalModelChamber` (invariant bases and the copy of the
datum), `LocalModelTorsor` (the unramified torsor), `LocalModelTwist` and `LocalModelGroup` (the
twisted torus, pinned group and torus inclusion), `LocalModelChart`, `LocalModelField` and
`LocalModelFrame` (characters in a chart, split root data through a field chart, and the facts
read through the generic and special frames), `LocalModelAssembly` (the ambient group) and `LocalModelFromAmbient` (the local Levi
model from an ambient group), each in the namespace `Langlands.Endoscopy.Weighted.LocalModel`.
