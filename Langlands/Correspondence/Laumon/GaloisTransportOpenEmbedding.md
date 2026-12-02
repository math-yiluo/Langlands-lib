# Open embedding of the Galois group of a finite extension

Module `Langlands.Correspondence.Laumon.GaloisTransportOpenEmbedding`, namespace
`Langlands.Henniart.Laumon`.

Let `KY / KX` be a field extension. Let `ΩY / KY` and `ΩX / KX` be extensions in the
same universe, with `ΩX / KX` algebraic, and let `τ : ΩY ≃+* ΩX` restrict to the identity
of `KX`. The Galois groups carry their Krull topologies.

The proof of `continuous_galoisTransportHom` factors `σ ↦ τ σ τ⁻¹` through the group
of `τ(KY)`-automorphisms of `ΩX`. The first map is conjugation along the field isomorphism
`KY ≃ τ(KY)`, so `Langlands.Ramification.Local.continuous_of_semilinear` gives continuity.
The second map is the continuous restriction of scalars
`Langlands.BrauerComparison.krullRestrictScalars`. The composite acts on `ΩX` by
`τ σ τ⁻¹`, as in `galoisTransportHom`.

For `isOpenEmbedding_galoisTransportHom`, assume also that `KY / KX` is finite and
`ΩY / KY` is Galois. A continuous injection from the compact source to the Hausdorff
target is an embedding. The image is the fixing subgroup of the finite intermediate
field `τ(KY)` and is open by `isOpen_range_galoisTransportHom`. This is the topology of
the Galois inclusion used for induction in Serre, *Local Fields*, VI §2, Proposition 4.
