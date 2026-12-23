# The fibre of `H¹(u → W, Z → G) → H¹(Γ, G/Z)` over the neutral class

Module `Langlands.Endoscopy.Rigid.QuotientMapFibre`.

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
Proposition 3.6, diagram (3.6) (printed pp. 574–575): for a finite central subgroup `Z ⊂ G`
with quotient `Ḡ`, the middle column `H¹(u → W, Z → Z) → H¹(u → W, Z → G) → H¹(Γ, Ḡ)` is
exact, that is, the fibre of the map `a : H¹(u → W, Z → G) → H¹(Γ, Ḡ)` over the neutral class
equals the image of `H¹(u → W, Z → Z)`. This is the second conjunct of the Library statement
`Langlands.Endoscopy.Rigid.QuotientMapStatement` (`CohomologyStatement.lean`).

## Main result

`QuotientMap.fibre_neutral`: let `K/F` be Galois, `W` an extension of `Γ = Gal(K/F)` by `u(K)`
(`UExtension F K`), `z : Z ⟶ G` a monomorphism of group schemes with central image, where
`G` is affine and locally of finite type over `F`, and `q : G ⟶ Q` a morphism that is
surjective on `K`-points with kernel `Z(K)` on `K`-points (`hker`). Assume every projection
`levelProj i : u(K) → u_{E/F,n}(K)` is surjective (`hsurj`). Then for every class
`x ∈ H¹(u → W, Z → G)` (`SchemeRigidH1 W z`),

`schemeToQuotient W z q _ x = neutral` if and only if `x` lies in the range of
`schemeMap W (𝟙 Z) z z (𝟙 Z) _ : H¹(u → W, Z → Z) → H¹(u → W, Z → G)`.

The hypothesis `hsurj` is the content of the Library statement
`Langlands.Endoscopy.Rigid.LevelProjSurjectiveStatement` (for `K` a separable closure of a
field `F` of characteristic `0`); `fibre_neutral` takes it as an explicit hypothesis.

`QuotientMap.fibre_of_levelProjSurjective` is the second conjunct of `QuotientMapStatement`,
with the hypotheses of that statement (`K` a separable closure of `F`, `IsLocalInvariant F K inv`),
assuming `LevelProjSurjectiveStatement` as a hypothesis `hL`. It applies `fibre_neutral` with
`hsurj := hL F K`; `IsGalois F K` is the Mathlib instance `IsSepClosure.isGalois`, and
`CharZero F` comes from `QuotientMap.charZero_of_isLocalInvariant`: in the nonarchimedean case
of `IsLocalInvariant` characteristic `0` is part of the hypothesis, and in the archimedean case
a ring isomorphism `F ≃+* ℝ` or `F ≃+* ℂ` transports characteristic `0`
(`charZero_of_injective_ringHom`).

## Auxiliary results

- `QuotientMap.affinePointsTarget_injective`: a monomorphism `z : Z ⟶ G` (`Mono z.hom.hom`)
  is injective on `K`-points; the proof is `cancel_mono` for the morphism of schemes.
- `QuotientMap.smul_isLocallyConstant`: for `K/F` Galois and `G` affine and locally of finite
  type over `F`, the orbit map `σ ↦ σ • g` of a `K`-point `g` is locally constant on
  `Gal(K/F)` with the Krull topology. The coordinates of `g` lie in a finite subextension `E`
  (`IdentityComponent.exists_finite_fixing_algHoms`), so `τ • g = σ • g` for `τ` in the open
  coset `σ · Gal(K/E)`.

## Proof of `fibre_neutral`

Write `zK`, `qK` for the maps induced on `K`-points.

*If.* For `y = [c]` with `c` a rigid cocycle valued in `Z(K)`, the image of
`schemeMap … y` is the class of `σ ↦ qK (zK (c (s σ)))`, which is `1` because `qK` kills
`Z(K)`; the class is neutral, witnessed by the element `1`.

*Only if.* Let `x = [c]` with `c : W → G(K)` a rigid cocycle. Neutrality gives `a ∈ Ḡ(K)`
with `qK (c (s σ)) = a⁻¹ · σ(a)` for all `σ ∈ Γ`, where `s` is the section of `W → Γ` used by
`schemeToQuotient`. Lift `a = qK b` by surjectivity of `qK`. For `w ∈ W`, the value
`b⁻¹ · c(w) · w(b)` is killed by `qK` (using `quotient_cocycle_congr` to replace `w` by
`s (proj w)`), hence equals `zK (d w)` for a unique `d w ∈ Z(K)` by `hker` and injectivity
of `zK`. Then:

1. `d` is a 1-cocycle of `W` with values in `Z(K)`: after applying the injective `zK`, this is
   the cocycle identity of `c` and the action of `W` through `Γ`, using that the twisting
   element cancels.
2. `d` is locally constant: `zK ∘ d = (w ↦ b⁻¹ · c(w) · proj(w) • b)` is locally constant by
   local constancy of `c`, by `smul_isLocallyConstant` and continuity of `proj`, and
   `IsLocallyConstant.desc` with the injective `zK` descends it.
3. `d` is rigid. The restriction of `c` to `u(K)` is `φ = ψ ∘ levelProj i` with
   `ψ : u_{E/F,n}(K) →* G(K)` and values of `φ` in `Z(K)`. Since `levelProj i` is surjective
   (`hsurj`), `ψ` takes all its values in `Z(K)`, so `ψ' = zK⁻¹ ∘ ψ` is a homomorphism
   `u_{E/F,n}(K) →* Z(K)` (`MonoidHom.ofInjective`). On `x ∈ u(K)`, `W.incl x` acts trivially
   and `c (W.incl x)` is central (`pointSubgroup_le_center`), so
   `b⁻¹ · c(incl x) · b = c(incl x) = zK (ψ' (levelProj i x))`; thus the restriction of `d` to
   `u(K)` is the algebraic homomorphism `ψ' ∘ levelProj i`, valued in `Z(K)`.
4. The class of `d` in `H¹(u → W, Z → Z)` maps to `x`: by construction
   `c(w) = (b⁻¹)⁻¹ · zK (d w) · w(b⁻¹)`, the cohomology relation witnessed by `b⁻¹`.

Without the surjectivity hypothesis, `ψ` is only known to take values in `Z(K)` on the image
of `levelProj i`, and step 3 has no homomorphism `u_{E/F,n}(K) → Z(K)` to offer.
