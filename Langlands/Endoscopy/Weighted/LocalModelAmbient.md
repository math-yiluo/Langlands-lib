# The ambient unramified group with an integral model and a split torus

This module defines the structure `Langlands.Endoscopy.Weighted.LocalModel.Ambient F π ρ`.
It collects the data about the ambient group that the construction of a `LocalLevi`
(module `Langlands.Endoscopy.Weighted.LocalLieFamily`) needs, before any Levi subgroup or
pinning is chosen. The module proves nothing.

Let `F` be a nonarchimedean local field with valuation ring `𝒪[F]`, residue field `𝓀[F]`
and separable closure `K`. Let `π : UnramifiedQuotient F Γ` and `ρ : Γ →* D.datum.Aut`.
An `Ambient F π ρ` consists of:

* a group scheme `G` over `F`, affine and locally of finite type, and connected reductive;
* an integral model `model : IntegralModel 𝒪[F] F G` that is smooth and whose special fibre
  (base change along `Spec 𝓀[F] → Spec 𝒪[F]`) is connected reductive;
* a commutative group scheme `T` over `𝒪[F]` with a homomorphism `j` into the model, such that
  `T` is a torus (`RelativeTorus.IsTorus`), `j` is a closed subgroup, and the special fibre of
  `j` is a maximal torus;
* writing `T_F` for the generic fibre of `T` (affine) and `t : T_F → G` for the generic fibre of
  `j` followed by the generic isomorphism of the model: the base change of `T_F` to `K` is split
  and `t` becomes a maximal torus over `K`;
* a root datum of `(G_K, T_K)` (`IsRootDatumOf`), reduced, indexed by a finite type `rootIndex`
  in the universe of `F`;
* an identification with the abstract datum: a lattice isomorphism
  `weight : D.X ≃ X^*(T_K)` and a bijection `index : rootIndex ≃ D.I` carrying the roots of `D`
  to the roots of `G` and preserving the pairing of characters with coroots. These are the
  fields of `LeviCoordinates` for the full set of roots;
* the Galois condition: for every `σ ∈ Gal(K/F)` and `χ ∈ D.X`, the Galois action
  `characterLattice.galoisRepresentation F K T_F σ` sends `weight χ` to
  `weight ((ρ (π.proj σ)).weightEquiv χ)`.

The instance fields (affineness, finite type, finiteness of the index type) are declared as
instances.

## Origin

Derived. An unramified group over `F` with a reductive model over `𝒪[F]` contains a maximal
torus over `𝒪[F]` whose generic fibre splits over an unramified extension, and the Galois group
acts on its characters through an unramified quotient. The structure records these data,
with the action on characters prescribed by `ρ`, in the form used by the fields of
`LocalLevi` and `LocalLevi.Integral`.
