# `H¹_ab(u → W, Z → G)` and `Ȳ_{+,tor}(Z → G)` for connected reductive groups

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016) (source id `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`; PDF page = printed
page − 557), §3.4 (printed p. 577), §4.1 (pp. 578–580: Lemma 4.2 and the definition of
`Ȳ_{+,tor}` on `𝓡`), §4.7 (pp. 587–590, Theorem 4.11). The arXiv version (1304.3292) writes
`H¹_sc` for the published `H¹_ab`.

## `H¹_ab` (§3.4)

For `[Z → G] ∈ 𝓡` and `z₁, z₂ ∈ Z¹(u → W, Z → G)`, let `G¹` be the twist of `G` by the image of
`z₁` in `Z¹(Γ, G_ad)`. Then `z₂ z₁⁻¹ : w ↦ z₂(w) z₁(w)⁻¹` lies in `Z¹(u → W, Z → G¹)`, and the classes
of `z₁, z₂` are equivalent when `z₂ z₁⁻¹` is the image of an element of `Z¹(Γ, G¹_sc)`.
`H¹_ab(u → W, Z → G)` is the quotient of `H¹(u → W, Z → G)` by this relation; it is Borovoi's
abelianized cohomology for rigid cocycles (Borovoi, 1998).

- `IsLiftedConjugate p g y y'` expresses `y' = Ad(g)(y)` for the conjugation action of `G(K)` on
  `G_sc(K)` lifting conjugation along `p : G_sc → G`. Over the separably closed field `K` every
  `g ∈ G(K)` is `c · p(ỹ)` with `c` central and `ỹ ∈ G_sc(K)`, since `G = Z(G)° · G_der` and
  `G_sc(K) → G_der(K)` is onto; `Ad(g)(y) = ỹ y ỹ⁻¹` does not depend on the decomposition because
  the preimage of the centre in `G_sc` is the centre.
- `AbRelation W z p z₁ z₂` is the relation on rigid cocycles: there is a locally constant
  `y : Γ → G_sc(K)` with `z₂(w) z₁(w)⁻¹ = p(y(w̄))` and `y(στ) = y(σ) · Ad(z₁(w))(σ y(τ))` for
  `w ↦ σ`, i.e. `y ∈ Z¹(Γ, G¹_sc)`.
- `AbelianizedH1 W z p` is the quotient of `H¹(u → W, Z → G)` (as `Quot`, which uses the equivalence
  relation generated; Kaletha checks that the relation is already an equivalence relation), and
  `AbelianizedH1.mk` the projection.

## `Ȳ_{+,tor}(Z → G)` (§4.1)

- `ReductiveObject F` packages `[Z → G]` with `q : G → Ḡ` and the simply connected cover
  `π : G_sc → D` of the derived subgroup `d : D → G`; `ReductiveObject.IsValid X K` says that `G`,
  `Ḡ` are connected reductive, `z` is a finite central monomorphism, `q` is surjective on
  `K`-points with kernel `Z(K)`, and `π` is the simply connected derived cover
  (`IsSimplyConnectedDerivedCover`).
- The conditions on `q` concern `K`-points only. In characteristic `0` they mean that `q` is the
  quotient of `G` by `Z`: finite and smooth group schemes over `F` are then determined by their
  `K`-points, so `q` is the fppf quotient
  (`GroupScheme.RelativeRoot.IsFppfQuotient (GroupScheme.SubgroupFunctor.range X.z) X.q`) and a
  central isogeny, and `Ḡ = G/Z`. In characteristic `p` they do not. With `G = Ḡ = 𝔾_m`,
  `q = id` and `Z = μ_p` they hold because `μ_p(K) = 1`, but `q` is not the quotient by `μ_p`.
  Over an algebraic closure of `𝔽₂`, the Frobenius isogeny `q : PGL₂ → PGL₂` with `Z = 1`
  satisfies them, but its kernel is not central, so it is not a central isogeny, and it induces
  `0` on `π₁(PGL₂) = ℤ/2`. Statements that need the genuine quotient take it as a hypothesis,
  for example `GroupScheme.IsCentralIsogeny X.q`.
- Kaletha defines `Ȳ_{+,tor}(Z → G)` as the limit, over the maximal tori `S` of `G` with the
  isomorphisms `Ad(g)` of Lemma 4.2, of the colimits over splitting fields of
  `[X_*(S/Z)/X_*(S_sc)]^N / I(X_*(S)/X_*(S_sc))`. The definitions here use `π₁(Ḡ)` for
  `X_*(S/Z)/X_*(S_sc)` and `π₁(G)` for `X_*(S)/X_*(S_sc)`, with the Library's algebraic
  fundamental groups (`AlgebraicFundamentalGroup.fundamentalGroup`, computed on a chosen maximal
  torus and simply connected cover, with the canonical comparisons between choices and the Galois
  action `fundamentalGroupGalois`). When `q` is the quotient `G → G/Z`, its restriction to `S` is
  `S → S/Z = S̄` and `Ḡ_sc = G_sc`, so `π₁(Ḡ) = X_*(S/Z)/X_*(S_sc)` and these groups realize
  exactly Kaletha's limit. For an arbitrary valid `X` they are defined but can differ from it.
- `augmentationImageRed` is `I π₁(G) ⊆ π₁(Ḡ)` (the image of `π₁(G)` under the map
  `fundamentalGroupMap` of `q`); `YbarPlusRed` is `π₁(Ḡ)/I π₁(G)`.
- `IsNormZero` says that `x ∈ π₁(Ḡ)` is killed by the norm of a level whose group acts trivially
  on `π₁(Ḡ)`; `YbarPlusTorRed` is the span of the classes of such elements, which is the colimit
  (union) of Kaletha's quotients. By Kaletha's proof of Proposition 5.3 it is the torsion of
  `π₁(Ḡ)/I π₁(G)` when `F` is `p`-adic, and can be smaller when `F = ℝ`.

## The family of Theorem 4.11

`ReductiveFamily W` is a family of bijections `Ȳ_{+,tor}(Z → G) ≃ H¹_ab(u → W, Z → G)` on `𝓡`.
`IsKalethaReductiveFamily W ιT ι` lists the properties of Theorem 4.11, relative to the family
`ιT` of Theorem 4.8:

- `natural`: for a morphism `f : G → G'` of `𝓡` (with `f̄ : Ḡ → Ḡ'` and `g : Z → Z'`), the image of
  `ι(y)` is `ι(y')` whenever a representative of `y` maps to a representative of `y'` under
  `π₁(f̄)`;
- `extends_torus`: for a torus object `[Z_S → S]` and a morphism to `[Z → G]` (for example the
  inclusion of a maximal torus containing `Z`), the image of `ιT(y)` in `H¹_ab` is `ι(y')` when a
  representative `ȳ ∈ X_*(S̄)` of `y` maps to a representative of `y'` under
  `LocalDuality.torusToFundamental` followed by `π₁(f̄)`.

Kaletha's lifting of the map (4.4) `Ȳ_{+,tor} → Hom(u, Z)^Γ` follows from `extends_torus` and the
lifting property of `ιT`, since (4.4) is obtained from (4.2) through tori and every class comes
from a fundamental torus (Corollary 3.7). Statements are in
`Langlands.Endoscopy.Rigid.AbelianizedStatement`.
