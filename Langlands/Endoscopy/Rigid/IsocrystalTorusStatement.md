# Statements: Kottwitz's isomorphism for tori and its comparison with rigid inner twists

Source: T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), 61–101,
cited from the author's arXiv version 1502.00650v2 (source id
`kaletha-rigid-vs-isocrystals-1502-00650-v2`, SHA-256
`067aa7999a96980da07ebf90ab5cf7b30819a34235460c0818ad6d96dae2cfb3`; numbering of the arXiv
version), §3.1 (display (3.4)) and §3.3 (Proposition 3.2); and T. Kaletha, *Rigid inner forms of
real and p-adic groups*, Ann. of Math. 184 (2016), 559–632 (SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), Theorem 4.8 for the
isomorphism `ι` used in Proposition 3.2. The author's errata (`kaletha-errata-addenda-2024`, §4)
concern §6 of the first paper and do not affect §3. The file states both results and does not
prove them.

Both statements take `F` a `p`-adic field of characteristic `0` (`IsNonarchimedeanLocalField F`,
`CharZero F`) and `K` a separable closure, as in the source.

## `KottwitzTorusStatement`

For a distinguished extension `1 → 𝔻 → 𝓔 → Γ → 1` (`DExtension.IsDistinguished` with the local
invariant):

1. there is a family `κ` satisfying `IsKottwitzTorusFamily` (natural on cocycles, composite with
   the Newton map equal to `N^⋄`), and for every torus `S` the map `κ_S : X_*(S) → B(S)` is
   surjective and `κ_S(y) = κ_S(y')` exactly when `y − y' ∈ I X_*(S)` (`augmentationImage (𝟙 S)`,
   the span of the `σ m − m`). So `κ_S` induces a bijection `X_*(S)_Γ → B(S)`: this is Kottwitz's
   isomorphism (3.3) with the properties displayed in (3.4);
2. any two families satisfying `IsKottwitzTorusFamily` are equal. The argument is the one recalled
   in `Langlands.Endoscopy.Rigid.IsocrystalTorus`: the Newton map is injective on an induced torus
   (its kernel is the image of `H¹(Γ, S̃) = 0`), and every torus is a quotient of an induced torus
   on cocharacters.

The second part is what makes the characterization by properties pin down Kottwitz's map.

## `TorusComparisonStatement`

Proposition 3.2 of the source: for a torus `S` with `Y = X_*(S)`, Kottwitz's isomorphism
`X_*(S)_Γ → B(S)`, followed by the comparison map `B(S) → H¹(u → W, S → S)` of (3.14) and by
Kaletha's isomorphism `H¹(u → W, S → S) → ((Y ⊗ ℚ)/IY)[tor]` (the inverse of `ι` of Theorem 4.8 of
the 2016 paper), is the map `Y/IY → ((Y ⊗ ℚ)/IY)[tor]`, `y ↦ y − N^⋄(y)`. Equivalently, the
comparison map sends the class of `y` to `ι(y − N^⋄(y))`.

The statement is formulated at a finite level. Let `W` be an extension of `Γ` by `u` with a
push-out map `f : W → 𝓔` (`IsPushoutMap`), `ι` a family with the properties of Theorem 4.8
(`IsKalethaTorusFamily`), and `κ` a family with `IsKottwitzTorusFamily`. Let `[Z → S]` be a valid
object of `𝒯` with quotient `q : S → S̄ = S/Z`, `E = K^N` a splitting field of `S` with
`n = [E : F] = [Γ : N]`, and `ȳ ∈ X_*(S̄)` with `n ȳ = q_*(n y − N_{E/F}(y))`. Since `q_*` identifies
`X_*(S) ⊗ ℚ` with `X_*(S̄) ⊗ ℚ` and has torsion-free target, this says `ȳ = q_*(y − N^⋄(y))`, so it
determines `ȳ` and expresses that `y − N^⋄(y)` lies in `X_*(S̄)`; the norm `N_{E/F}` kills it, and
its class `ȳ_t` in `Ȳ_{+,tor}` is the element the source assigns to `y`. The conclusion: the image of
`ι(ȳ_t) ∈ H¹(u → W, Z → S)` in `H¹(u → W, S → S)` (`schemeMap` along the identity of `S` and
`Z → S`) equals `comparisonMap` applied to `κ_S(y)`. Every class of `H¹(u → W, S → S)` comes from
some such `Z`, which is how the source's colimit `((Y ⊗ ℚ)/IY)[tor]` is reached.

The source's proof compares the two maps on the exact rows `Y/IY[tor] → Y/IY → [Y ⊗ ℚ]^Γ` and
`Y/IY[tor] → ((Y ⊗ ℚ)/IY)[tor] → (Y ⊗ ℚ)/Y`, using Lemma 3.1 (the formula for `φ : u → 𝔻`), settles
induced tori, and reduces to them by the surjectivity of `B(S̃) → B(S)` (Kottwitz, *Isocrystals with
additional structure II*, Proposition 10.4).
