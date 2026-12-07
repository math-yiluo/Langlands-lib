# Push-outs of split `K₂` covers of `SL₂` are Kubota's covers

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverRankOnePushoutProof` proves the
proposition `Langlands.Covering.BrylinskiDeligne.SplitK2Cover.SpecialLinearTwoKubotaPushoutEquivStatement`
of the module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverRankOne`, with its universe
parameters `u` (the field), `v` (the middle group `E`) and `w` (the coefficient group `A`).

## The statement

Let `k` be a field and `G = SL₂ = SpecialLinear.groupScheme (Fin 2) (CommRingCat.of k)`, with
`d = π = 𝟙 G` and the proof `SpecialLinear.isSimplyConnectedDerivedCover_id (Fin 2) k`. Fix a
split pinning `p` of `G`, a compatible pinning `q`, Chevalley data `CD` and `M`, a Weyl-invariant
quadratic form `Q` with bisector datum `δ`, a cover `S : SteinbergTorusCover q M δ E`, a
Steinberg symbol `s : SteinbergSymbol k A` with values in a commutative group `A`, and a root
`α`. The statement asks for a group isomorphism

`f : KubotaCover (rootKubotaPushoutSymbol Q α s) ≃* SplitK2CoverPushout.Cover S s`

from Kubota's cover of `SL(2, k)` for the symbol `(a, b) ↦ s(a, b)^{−Q(α^∨)}` onto the push-out of
`E` along `MilnorK2.lift s`, such that

1. `(SplitK2CoverPushout.extension S s).rightHom (f x) = rootSL2Hom q M α (projection _ x)`,
2. `f (inl _ a) = (SplitK2CoverPushout.extension S s).inl a` for `a ∈ A`,
3. `f (sectionMap _ (sl2Upper t)) = SplitK2CoverPushout.rootLift S s α t`,
4. `f (sectionMap _ (sl2Lower t)) = SplitK2CoverPushout.rootLift S s (−α) t`, where `−α` is
   `(chevalleySteinbergData CD .atLeastTwo).opposite α`.

No hypothesis is placed on the field, the symbol (`MilnorK2.lift s` need not be surjective), the
pinnings, the quadratic form, the groups or the cover.

## Proof

The reduction is the theorem `specialLinearTwoKubotaPushoutEquiv_of`: it derives the target from
`RootKubotaPushoutStatement` (module
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestrictionPushout`) and
`RankOneRootSL2HomBijectiveStatement` (module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverRankOne`),
taken as hypotheses `hhom` and `hbij`. Given the data above:

1. **The homomorphism.** `hhom S s α` gives a homomorphism
   `f : KubotaCover (rootKubotaPushoutSymbol Q α s) →* SplitK2CoverPushout.Cover S s` with the
   four properties 1–4. `RootKubotaPushoutStatement` is stated for any `G, D, C` with
   `IsAffineHom` instances; here it is used at `G = D = C = SL₂`.
2. **Two roots.** `SpecialLinear.card_rootIndex_fin_two q.pinning` (module
   `Langlands.GroupScheme.Reductive.SpecialLinearTwoRootCount`) gives
   `Nat.card q.pinning.rootIndex = 2`: here `q.pinning` is a split pinning of `C = SL₂`.
3. **Bijectivity of `rootSL2Hom`.** The composite `π ≫ d = 𝟙 ≫ 𝟙` is an isomorphism
   (`Category.comp_id`, then the instance `IsIso (𝟙 _)`), so
   `hbij q M _ hcard α : Function.Bijective (rootSL2Hom q M α)`.
4. **Five lemma.** `SplitK2CoverPushout.extension S s` is a Mathlib `GroupExtension` of `G(k)` by
   `A`, and `KubotaCover (rootKubotaPushoutSymbol Q α s)` is the extension
   `(kubotaCocycle _).Extension` of `SL(2, k)` by `A`. Properties 1 and 2 say that `f` lies over
   the bijective homomorphism `rootSL2Hom q M α` and is the identity on `A`, so
   `NormalizedTwoCocycle.Extension.mulEquivOfGroupExtension` (module
   `Langlands.GroupTheory.CocycleExtensionBijective`) turns `f` into a group isomorphism whose
   underlying map is `f`. It satisfies 1–4 because `f` does.

The theorem `specialLinearTwoKubotaPushoutEquiv : SpecialLinearTwoKubotaPushoutEquivStatement.{u, v, w}`
proves the target without hypotheses: it applies `specialLinearTwoKubotaPushoutEquiv_of` to the
Library theorems `SplitK2Cover.rootKubotaPushout : RootKubotaPushoutStatement.{u, v, w}` (module
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestrictionPushoutProof`) and
`SplitK2Cover.rankOneRootSL2HomBijective : RankOneRootSL2HomBijectiveStatement.{u}` (module
`Langlands.Covering.BrylinskiDeligne.RankOneRootSL2HomBijectiveProof`).

## Sources

- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by K₂*, Publ. Math.
  IHÉS 94 (2001): §11.1 with (11.1.4)–(11.1.5), printed pp. 72–73 (PDF pp. 68–69), the
  construction for groups isomorphic to `SL(2)`; §12.1 with Proposition 12.2, printed p. 78
  (PDF p. 74), central extensions of `SL(2)` by `K₂`.
- T. Kubota, *Topological covering of SL(2) over a local field*, J. Math. Soc. Japan 19 (1967),
  formula (2), printed p. 114 (PDF p. 1), the factor set of Kubota's cover.

The Lean proof does not follow a printed argument: it combines the two Library theorems named
above with the count of roots of `SL₂` and the short five lemma.
