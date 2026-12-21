# Kottwitz's isomorphism `X_*(S)_Γ → B(S)` for tori

Source: T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), 61–101,
cited from the author's arXiv version 1502.00650v2 (source id
`kaletha-rigid-vs-isocrystals-1502-00650-v2`, SHA-256
`067aa7999a96980da07ebf90ab5cf7b30819a34235460c0818ad6d96dae2cfb3`; numbering of the arXiv
version), §3.1, displays (3.2)–(3.4): the Newton map `B(S) → [X_*(S) ⊗ ℚ]^Γ`, Kottwitz's
functorial isomorphism `X_*(S)_Γ → B(S)` and the formula `N^⋄(y) = [E : F]⁻¹ N_{E/F}(y)` for its
composite with the Newton map. Kottwitz's construction is used as it is recalled there. The file
builds on `Langlands.Endoscopy.Rigid.Isocrystal` (the pro-torus `𝔻`, the extension `𝓔` and
`B(G)_bas`). It contains definitions only; the statements are in
`Langlands.Endoscopy.Rigid.IsocrystalTorusStatement`.

## Norms and splitting levels

- `cocharacterNorm N y` is the norm `N_{E/F}(y) = ∑_{τ ∈ Γ_{E/F}} τ(y)` of a cocharacter
  `y ∈ X_*(S)` (`Ylat F K S`), for the level `E = K^N` attached to the open normal subgroup
  `N = Gal(K/E)`. The sum runs over the quotient `Γ/N = Γ_{E/F}` (`(Level.ofSubgroup N).Quot`),
  each coset acting through a chosen representative. The sum is the norm when `N` acts trivially
  on `y`, which is the case in which it is used.
- `SplitsAt S N` says that `N` acts trivially on `X_*(S)`, i.e. that `E = K^N` splits `S`.

## The family and its characterization

- `KottwitzTorusFamily 𝓔` is the type of families of maps `X_*(S) → B(S)` indexed by the tori `S`
  over `F`. For a torus the centre is `S` itself and every element of `B(S)` is basic, so `B(S)` is
  `BasicH1 𝓔 (𝟙 S)`.
- `BasicH1.mk 𝓔 c z` is the class in `B(G)_bas` of a basic cocycle `z`.
- `IsKottwitzTorusFamily 𝓔 κ` lists two properties of Kottwitz's map:
  - `natural`: for a homomorphism of tori `f : S → S'`, if a basic cocycle `z` of `𝓔` in `S(K)`
    represents `κ_S(y)`, then the cocycle `f ∘ z` (any `z'` whose values are the images under `f`
    of the values of `z`) represents `κ_{S'}(f_*(y))`. This is the functoriality of (3.3),
    expressed on cocycles.
  - `newton`: if `E = K^N` splits `S` and the basic cocycle `z` represents `κ_S(y)`, then the
    restriction of `z` to `𝔻 ⊆ 𝓔` is the homomorphism `x ↦ N_{E/F}(y)(x_E)`. This is the statement
    that the composite of `κ` with the Newton map is `N^⋄`: as an element of
    `Hom_F(𝔻, S) = [X_*(S) ⊗ ℚ]^Γ`, the homomorphism `x ↦ N_{E/F}(y)(x_E)` is
    `[E : F]⁻¹ N_{E/F}(y)`, because the projection `𝔻 → 𝔾_m` to the level `E` is the character
    `1/[E : F]` of `X^*(𝔻) = ℚ`. The restriction to `𝔻` of a basic cocycle does not change within
    its class, since `S(K)` is commutative, so the condition holds for every representative.

These two properties determine the family, which is why the file characterizes Kottwitz's map by
them rather than by a construction. For an induced torus `S̃` the Newton map is injective, since
its kernel is the image of `H¹(Γ, S̃) = 0` (the exact row of (3.4)), so `newton` fixes `κ_{S̃}`.
Every torus `S` is a quotient `S̃ → S` of an induced torus with `X_*(S̃) → X_*(S)` surjective
(choose a free `ℤ[Γ_{E/F}]`-module mapping onto `X_*(S)` for a splitting field `E`), and `natural`
then fixes `κ_S`. The uniqueness half of `KottwitzTorusStatement` states this.
