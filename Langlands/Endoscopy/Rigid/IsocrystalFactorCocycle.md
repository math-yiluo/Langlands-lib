# The basic cocycle of a torus attached to an extended pure inner twist

Source: T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), 61–101,
cited from the author's arXiv version 1502.00650v2 (source id
`kaletha-rigid-vs-isocrystals-1502-00650-v2`), §4.2, the proof of the equality of transfer
factors on arXiv pp. 15–16. The module proves the cocycle part of that argument: the basic cocycle
`z_S` of `𝓔` in a maximal torus `S`, and the identification of the rigid invariant with the
image of `[z_S]` under the comparison map (3.14). The notions are those of
`Langlands.Endoscopy.Rigid.Isocrystal` (`DExtension`, `IsBasicCocycle`, `BasicH1`,
`IsPushoutMap`, `comparisonMap`), `Langlands.Endoscopy.Rigid.InnerTwist` (`RigidInnerTwist`,
`StableConjugate`, `invariant`), `Langlands.Endoscopy.Rigid.Cohomology` (`SchemeRigidH1`,
`schemeMap`) and `Langlands.Endoscopy.Rigid.IsocrystalFactor` (`IsExtendedPureInnerTwist`).

## `Langlands.GroupScheme.IsCentral.exists_hom_factor_maximalTorus` and `IsCentral.exists_factor_maximalTorus`

For a connected reductive group `G` over a field `k`, a central homomorphism `c : Z → G` and a
maximal torus `i : T → G`, there is `c_T : Z → T` with `c_T ≫ i = c`. This is the fact that the
centre of a connected reductive group lies in every maximal torus.
`IsCentral.exists_factor_maximalTorus` is the same statement for a commutative group scheme `C`,
with `c_T : C → T` a homomorphism of commutative group schemes.

Proof: `maximalTorusCentralizer` identifies the centralizer of `T` with the image of `i`, and
the scheme-theoretic centre lies in that centralizer, so `center G ≤ range i`. Since `c` is
central, `range c ≤ center G ≤ range i`. Then `factorsThrough_hom_iff_range_le` and
`SplitExistence.exists_hom_factor` (for the closed subgroup `i`, part of `IsMaximalTorus`)
give the factorization.

## `IsCanonicalCenterEmbedding.comp_eq` and `IsCanonicalCenterEmbedding.comp_eq_iso`

Let `zH : Z → H` be central with `H` connected reductive, and let `zH` be the canonical embedding
attached to `zG : Z → G` (`IsCanonicalCenterEmbedding`). Let `f : T_H → T` be an admissible
embedding (`IsAdmissibleEmbedding`) of the maximal torus `i_H : T_H → H` into `i : T → G`, and
`zT : Z → T` with `zT ≫ i = zG`. Then `zT ≫ j = zH` for every `j : T → H` with `f ≫ j = i_H`.

Proof: `zH` factors as `zT_H ≫ i_H` (`IsCentral.exists_hom_factor_maximalTorus`). The canonical
embedding condition for `f` gives `zT_H ≫ f = zT`, so `zT ≫ j = zT_H ≫ f ≫ j = zT_H ≫ i_H = zH`.

`comp_eq_iso` is the form used with identifications of finite central subgroups. If
`zs ≫ i = ζ_S ≫ zG` for an isomorphism `ζ_S : Z_S ≅ Z`, and the canonical embedding of `Z` into
`H` is `ζ ≫ zH'` for `ζ : Z ≅ Z'` and a central `zH' : Z' → H`, then
`zs ≫ j = (ζ_S ≪≫ ζ) ≫ zH'`. It is `comp_eq` applied to `zT = ζ_S⁻¹ ≫ zs`.

In Kaletha's argument (§4.2, p. 16) these give the compatibilities of the transported torus
`j = f⁻¹ ≫ i_H` with the centre `C` of `G` and with the finite central subgroup `Z`, which
`IsIsocrystalImage` requires.

## `extendedValue_mem`

Let `(ψ, x) : G → G'` be an extended pure inner twist (`IsExtendedPureInnerTwist`), `δ ∈ G(K)`
Galois fixed and `g ∈ G(K)` with `ψ(g δ g⁻¹)` Galois fixed. Then for every `e ∈ 𝓔` the element
`g⁻¹ x(e) σ_e(g)` centralizes `δ`, where `σ_e` is the image of `e` in `Γ`. This is the
`𝓔`-version of `invariantValue_mem` for rigid inner twists, with the same proof: the twisting
condition at `σ_e(g δ g⁻¹)` gives `x(e) σ_e(g) δ σ_e(g)⁻¹ x(e)⁻¹ = g δ g⁻¹`, because `δ` and
`ψ(g δ g⁻¹)` are rational. Conjugating by `g⁻¹` gives the claim.

## `extendedTorusCocycle_exists`

Kaletha's construction on p. 16. Let `f : W → 𝓔` be a push-out map (`IsPushoutMap`) and
`z : Z → G` central. Let `cG : C → G` be central. Let `t = (ψ, x_rig)` be a rigid inner twist
realized by `Z` and `x = x_iso` a basic cocycle of `𝓔` for `cG` with
`(ψ, x_iso)` an extended pure inner twist and `x_rig(w) = x_iso(f(w))`. Let
`d : StableConjugate t δ` with `g = d.conj`. Let `S` be a commutative group scheme with
`zs : Z_S → S`, `iS : S → G` and `cS : C → S` with `cS ≫ iS = cG`. Let
`κ : S(K) → G(K)_δ` be a bijective, Galois-equivariant homomorphism given on points by `iS` and
carrying `Z_S(K)` into `Z(K)`. Let `c ∈ H¹(u → W, Z_S → S)` with `κ_*(c) = inv(δ, δ')`
(`invariant`, which is defined using the surjectivity `hsurj` of `u → u_{E/F,n}`). Then there is a basic cocycle `z_S` of `𝓔` in `S(K)` such that:

1. `κ(z_S(e)) = g⁻¹ x_iso(e) σ_e(g)` for every `e ∈ 𝓔`;
2. for some open normal subgroup `N = Gal(K/E)` and some cocharacter `λ` of `C`,
   `z_S(x) = (cS_* λ)(x_E)` for every `x ∈ 𝔻(K)`;
3. the image of `c` in `H¹(u → W, S → S)` (`schemeMap` along `(𝟙 S, zs)`) is the image of
   `[z_S] ∈ B(S)` under the comparison map (3.14) (`comparisonMap`), i.e. the class of
   `w ↦ z_S(f(w))`.

Proof, as implemented:

* `u(e) = g⁻¹ x_iso(e) σ_e(g)` lies in the centralizer of `δ` (`extendedValue_mem`), and `u` is a
  cocycle of `𝓔` in `G(K)_δ`, by the cocycle identity of `x_iso`. It is locally constant because
  `x_iso` is and `σ ↦ σ(g)` is (the field `smooth` of `StableConjugate`, composed with the
  continuous `𝓔 → Γ`).
* `z_S = κ⁻¹ ∘ u`. Since `κ` is a Galois-equivariant isomorphism, so is `κ⁻¹`, and `z_S` is a
  locally constant cocycle in `S(K)`. Property 1 holds by construction.
* On `𝔻(K)`, `σ_x = 1` (`DExtension.proj_incl` of `Langlands.Endoscopy.Rigid.DExtensionCoordinate`), and `x_iso(x) = cG(λ(x_E))` for the level `E` and
  cocharacter `λ` of `IsBasicCocycle`. This value is central in `G(K)` because `cG` is central
  (`pointSubgroup_le_center`), so `u(x) = x_iso(x)`. On the other side,
  `κ((cS_* λ)(x_E)) = iS(cS(λ(x_E))) = cG(λ(x_E))` (`cocharacterEvalHom_map`). Since `κ` is
  injective, `z_S(x) = (cS_* λ)(x_E)`. This gives property 2, and `z_S` is basic for `𝟙 S`.
* For property 3, write `c` as the class of a rigid cocycle `r`. The hypothesis
  `κ_*(c) = inv(δ, δ')` gives `a ∈ G(K)_δ` with `g⁻¹ x_rig(w) σ_w(g) = a⁻¹ κ(r(w)) w(a)` for all
  `w ∈ W`. Applying `κ⁻¹` and using `x_rig(w) = x_iso(f(w))` and `σ_{f(w)} = σ_w` (the field `proj`
  of `IsPushoutMap`) gives `z_S(f(w)) = b⁻¹ r(w) w(b)` with `b = κ⁻¹(a)`. These are the
  cocycles of the two classes in `H¹(u → W, S → S)`, so the classes agree.

In Kaletha's argument property 3 combines with Proposition 3.2 (`TorusComparisonStatement`) and
the injectivity of `H¹(u → W, Z_S → S) → H¹(u → W, S → S)` (`schemeMap_id_injective` of
`Langlands.Endoscopy.Rigid.TorusUniquenessAlgebra`) to identify `c` with `ι(ȳ)`. Property 2 is the input for comparing the
Newton point of `[z_S]` with the centre of `G`.
