# Local maps into relative Weil groups in a tower

The module `Langlands.ClassFieldTheory.Global.RelativeWeilLocalTowerStatement`
contains one proposition definition,
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.LocalRelativeWeilMapTowerStatement`,
with universe parameter `u`. It returns `Prop`. The file states the
proposition and does not prove it.

The statement uses the predicate `IsLocalRelativeWeilMap` of
`Langlands.ClassFieldTheory.Global.LocalRelativeWeilMap`. Its three conditions
are explained in that module's Markdown. For a place `t` of `E` above a place
`v` of `F`, `IsLocalRelativeWeilMap v t e ι` says the following.

1. The candidate `e` for `E_t` satisfies the geometric normalization
   `GeometricWeilReciprocityRelation`.
2. The image of `ι g` in `Gal(E/F)` acts on `E` as the Galois image of `g`
   does, through the embedding `E → E_t → \bar{F_v}` given by
   `completionClosureEmbedding v t`.
3. For every `y` in the local Weil group `W_{E_t}` of `towerPadicField v t`,

   `ι (completionWeilMap v t y) = (inclusion c F E (i_t (e([y]))))⁻¹`.

   Here `[y]` is the image of `y` in the topological abelianization of
   `W_{E_t}`, so `e([y]) ∈ E_tˣ`. In Lean this unit is
   `LocalFactor.RankOne.reciprocityUnits (towerPadicField v t) e y`. The map
   `i_t = NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 E) E t` (Mathlib)
   sends a unit of `E_t` to the idele class supported at `t`, and `inclusion c F E` is the inclusion
   `C_E → W_{E/F}`. The inverse is taken after the inclusion. This is the
   inversion on `C_E` that matches the geometric normalization of `e` to the
   arithmetic normalization of the class extensions.

The predicate `IsLocalRelativeWeilMap w t e' ψ` used for `ψ` below consists
of the same three conditions with `K`, `w` and `e'` in place of `F`, `v` and
`e`.

## Data

- `c : FundamentalClass.ClassFamily.{u}` is a class family, and
  `h : FundamentalClass.Restriction c` says that it is compatible with
  restriction to intermediate fields. This is the restriction relation
  `res u_{E/F} = u_{E/K}`.
- `F K E : Type u` are number fields with algebras `F → K`, `F → E`,
  `K → E`, `[IsScalarTower F K E]` and `[IsGalois F E]`. Inside the
  conclusion, `IsGalois K E` is installed with `letI` from the published
  `IsGalois.tower_top_of_isGalois F K E`. This is the same instance that
  `restrictionInclusion` uses.
- `v`, `w`, `t` are finite places (`Langlands.Global.FinitePlace`) of `F`,
  `K`, `E`. The instance arguments are `[w.asIdeal.LiesOver v.asIdeal]`,
  `[t.asIdeal.LiesOver w.asIdeal]` and `[t.asIdeal.LiesOver v.asIdeal]`. The
  third follows from the first two. It is a separate argument because
  `IsLocalRelativeWeilMap v t` takes it as an instance. `LiesOver` is a
  proposition, so the extra argument adds no data.
- `e : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v t)` is a
  reciprocity candidate for `E_t`, packaged over `ℚ_p` with `p` the residue
  prime of `v`.
- `ι : W_{F_v} →ₜ* RelativeWeilGroup c F E` is a continuous homomorphism from
  the actual local Weil group `localWeilGroup (padicField v)`. The relative
  Weil group is an extension of `E ≃ₐ[F] E` by `C_E`. Its topology, found by
  instance search, is the product topology in the coordinates
  `C_E × Gal(E/F)` (`Langlands.NormalizedTwoCocycle.Extension.homeomorphProd`
  in `Langlands.GroupTheory.CocycleExtension`).
  The factor `C_E` carries the quotient topology of the idele group modulo
  the principal ideles. The factor `Gal(E/F)` carries Mathlib's Krull
  topology on `E ≃ₐ[F] E`, which is discrete because `E/F` is finite.
  `LocalRelativeWeilMapStatement` uses the same topology. For `ψ` below the
  same description holds with `K` in place of `F`.
- `e' : ReciprocityCandidate (towerPadicField w t)` is a reciprocity candidate
  for the same field `E_t`, now packaged over the residue prime of `w`.

## The proposition

Assume `IsLocalRelativeWeilMap v t e ι`. Assume also that `e'` satisfies
`GeometricWeilReciprocityRelation (towerPadicField w t)
(towerPadicField w t).canonicalTopologicalData e'`. Then there exist
`s : RelativeWeilGroup c F E` and a continuous homomorphism
`ψ : localWeilGroup (padicField w) →ₜ* RelativeWeilGroup c K E` such that

- `IsLocalRelativeWeilMap w t e' ψ` holds, and
- for every `g : localWeilGroup (padicField w)`,

  `restrictionInclusion c F E K h (ψ g) = s * ι (completionWeilMap v w g') * s⁻¹`,

  where `g' = (padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm g`.

The maps in the identity are published constructions.

- `restrictionInclusion c F E K h : RelativeWeilGroup c K E →ₜ*
  RelativeWeilGroup c F E` is defined in
  `Langlands.ClassFieldTheory.Global.RelativeWeilGroup`. It is the inclusion of
  the intermediate-field extension, formed with the restriction relation `h`.
  The published `range_restrictionInclusion` shows that its image is the
  inverse image of `Gal(E/K)` under the projection to `Gal(E/F)`.
- `completionWeilMap v w : W_{K_w} →ₜ* W_{F_v}` is the actual local Weil map
  along the completion embedding `F_v → K_w`. Here `K_w` is the package
  `towerPadicField v w`, indexed by the residue prime of `v`.
- `padicFieldAtWeilEquiv w (residuePrime_eq v w)` is defined in
  `Langlands.Global.Arithmetic.HenniartGlobalizationStatement`. It identifies
  the local Weil group of `towerPadicField v w` with that of the canonical
  package `padicField w`. These are the same completion with the residue
  prime index transported along `residuePrime w = residuePrime v`. The
  definition is the identity after substitution of this equality.

The same place `t` is used for both relative Weil groups. The intermediate
map `ψ` is supplied for every geometric candidate `e'`. The statement assumes
no relation between `e` and `e'`. Each is a geometric reciprocity
isomorphism of `E_t`, for its own prime index. The statement assumes
nothing more about `c` than `h`. When no `ι` satisfies the hypothesis it is
vacuous. For the arithmetic fundamental classes, existence of such `ι` is
`LocalRelativeWeilMapExistenceStatement`, proved as
`localRelativeWeilMapExistence` in
`Langlands.ClassFieldTheory.Global.LocalRelativeWeilMapExistenceProof`.

## Why conjugation appears

In Tate's formulation all local and global identifications come from one
embedding `i : \bar F → \bar{F_v}`. Then the restriction of `θ_v` to
`W_{K_w}` is itself a local-global map for `K`, and the square commutes
exactly (see below). In the Library each completion has its own algebraic
closure, chosen by Mathlib. `completionWeilMap v w` uses the chosen
isomorphism `\bar{F_v} ≅ \bar{K_w}` over `F_v → K_w`. Condition 2 for `ι`
uses the embedding `E_t → \bar{F_v}` of `completionClosureEmbedding v t`.
Condition 2 for `ψ` uses `E_t → \bar{K_w}` of `completionClosureEmbedding w t`.
Write `j_v : E → \bar{F_v}` for the first embedding restricted to `E`, and
`j_w : E → \bar{F_v}` for the second one composed with `\bar{K_w} ≅ \bar{F_v}`.
There is an automorphism `σ` of `\bar{F_v}` over `F_v` with `j_w = σ ∘ j_v`.
Since `E/F` is Galois, `σ` maps `j_v(E)` onto itself, so there is a unique
`τ ∈ Gal(E/F)` with `j_v ∘ τ = σ ∘ j_v = j_w`. Take `s ∈ W_{E/F}` with
projection `τ⁻¹`. Conjugation by `s` sends a Galois image `ρ` to `τ⁻¹ ρ τ`.
If `ρ` acts through `j_v` as `g` does, then `τ⁻¹ ρ τ` acts through `j_w` as
`g` does: `j_w(τ⁻¹ ρ τ a) = j_v(ρ(τ a)) = g(j_v(τ a)) = g(j_w(a))`. This is
the form of condition 2 that `ψ` needs. The statement therefore asserts the
square only up to an inner automorphism of `W_{E/F}`. The proposition
`LocalRelativeWeilMapConjugacyStatement` in
`Langlands.ClassFieldTheory.Global.LocalRelativeWeilMapStatement` gives the
analogous ambiguity for a single field: two maps for the same candidate are
conjugate by `C_E`.

## Route of a proof

The following argument is described here and not formalized in this module.

- Let `σ` and `τ` be as in the previous section, so `j_w = σ ∘ j_v` and
  `j_v ∘ τ = j_w` on `E`. The projection `W_{E/F} → Gal(E/F)` is surjective.
  Choose `s` with projection `τ⁻¹`, so that `s⁻¹` lies over `τ`.
- Conjugation by `s` turns `ι` restricted along `completionWeilMap v w` into
  a map whose Galois images `τ⁻¹ ρ τ` lie in `Gal(E/K)`. The reason is that
  they act through `j_w` as elements of the image of `W_{K_w}`, and on `K`
  the embedding `j_w` factors through `K → K_w`, which these elements fix.
  By `range_restrictionInclusion` the map factors through the open embedding
  `restrictionInclusion`, and this defines `ψ`.
- Condition 2 for `ψ` follows from condition 2 for `ι` by the computation in
  the previous section.
- For condition 3, let `τ_t` be the automorphism of `E_t` over `F_v` induced
  by `σ`. Then `τ` lies in the decomposition group of `t` and acts on `E_t`
  as `τ_t`. Let `y ∈ W_{E_t}` and `a = e'([y])`. Both `e` and `e'` are
  geometric. By the published uniqueness theorem
  `Langlands.LocalClassField.geometricWeilReciprocityUniqueness`, they agree
  once the two packages of `E_t` are identified.
  The image of `y` in `W_{F_v}` along `K_w` is the conjugate by `σ` of its
  image along the direct map. By naturality of geometric reciprocity under
  `σ`, that conjugate is `completionWeilMap v t y'` for some `y'` with
  `e([y']) = τ_t(a)`. Condition 3 for `ι` gives
  `ι (completionWeilMap v t y') = (inclusion c F E (i_t (τ_t a)))⁻¹`. The
  published `conjugation` formula
  `x * inclusion c F E b * x⁻¹ =
  inclusion c F E (ideleClassEquiv (projection c F E x).toRingEquiv b)`
  (`ideleClassEquiv` is in `Langlands.Global.AdelicFunctoriality`),
  applied to `x = s⁻¹` over `τ` and `b = i_t a`, gives
  `inclusion c F E (i_t (τ_t a)) = s⁻¹ * inclusion c F E (i_t a) * s`.
  Hence the conjugate by `s` of that value is `(inclusion c F E (i_t a))⁻¹`.
  This element is the image under `restrictionInclusion` of
  `(inclusion c K E (i_t a))⁻¹`, by `restrictionInclusion_inclusion`.
  Injectivity of `restrictionInclusion` then gives condition 3 for `ψ`.

## Comparison with the source

J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33, Part II
(1979), pp. 3–26; source `tate-1979-number-theoretic-background`, SHA256
`c890894fe19783890cc4def2c5bf92a18d71619acf8ba7005aefce4984fe70d6`. Printed
page `p` is PDF page `p + 9`.

- §1.1, printed pp. 3–4 (PDF pp. 12–13). `W_E = φ⁻¹(G_E)`, and `W_E` is a
  Weil group for `\bar F/E`. The relative group is
  `W_{E/F} = W_F / W_E^c` (1.1.1).
- §1.2, printed pp. 4–5 (PDF pp. 13–14). For `E/F` Galois, `W_{E/F}` is an
  extension of `Gal(E/F)` by `C_E`, with class `a_{E/F}`. By (1.2.4),
  `res a_{E/F} = a_{E/E'}` for `F ⊆ E' ⊆ E`. For `E' = K`, the subgroup
  `W_K / W_E^c = W_{E/K}` of `W_{E/F}` is the inverse image of `Gal(E/K)`, and
  its class is the restricted class. In the Library this is
  `restrictionInclusion` under `FundamentalClass.Restriction c`.
- Proposition (1.6.1), printed pp. 8–9 (PDF pp. 17–18). For an embedding
  `i : \bar F → \bar{F_v}` and each finite `E` with induced completion `E_v`,
  there is a continuous `θ_v : W_{F_v} → W_F`. It is compatible with
  `G_{F_v} → G_F` and, on `W_{E_v}`, with `r_{E_v}`, `r_E` and
  `η : E_vˣ → C_E`.

The statement is a derived finite-level consequence of these passages; the
source does not state it in this form. Take `i` inducing `t`, hence `w` and
`v`. By the first diagram of (1.6.1), `θ_v` maps the inverse image `W_{K_w}`
of `G_{K_w}` into `W_K = φ⁻¹(G_K)`. With the same `i`, the restriction
`θ_v|W_{K_w}` satisfies the diagrams of (1.6.1) for `K`, because `W_K` is a
Weil group for `\bar F/K` (§1.1). Reduction modulo `W_E^c` gives a map
`W_{K_w} → W_{E/K}`. Composed with `W_{E/K} ⊆ W_{E/F}`, it is the
restriction of the map `W_{F_v} → W_{E/F}` induced by `θ_v`. The Library's
`IsLocalRelativeWeilMap` is the finite-level form of these diagrams. It uses
the geometric normalization and the inversion on `C_E` explained in
`Langlands.ClassFieldTheory.Global.LocalRelativeWeilMap`. Its fixed local
closures replace the single embedding `i`, which gives the conjugation by `s`.
