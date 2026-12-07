# Proof that covers of SL₂ by K₂ are Kubota's covers

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverSpecialLinearTwoKubotaProof`
proves the statement
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.SpecialLinearTwoKubotaEquivStatement`
of the module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverRankOne`, with
its universe parameters `u` (the field) and `v` (the group \(E\)) and no
further hypothesis.

## The statement

Let \(k\) be any field and \(G = \mathrm{SL}_2 = {}\)`SpecialLinear.groupScheme (Fin 2) (CommRingCat.of k)`,
taken as its own simply connected derived cover (\(D = C = G\), \(d = \pi = 𝟙\),
`SpecialLinear.isSimplyConnectedDerivedCover_id (Fin 2) k`). For every split
pinning \(p\) of \(G\), compatible pinning \(q\), Chevalley Lie data `CD`,
Chevalley model `M`, Weyl-invariant quadratic form \(Q\), bisector datum
\(\delta\), cover `S : SteinbergTorusCover q M δ E` of \(G(k)\) by \(K_2(k)\) and
root \(\alpha\), there is a group isomorphism
\(f\colon\)`KubotaCover (rootKubotaSymbol Q α)`\(\;\cong E\) from Kubota's cover
of \(\mathrm{SL}(2, k)\) for the symbol \(\{a, b\}^{-Q(\alpha^\vee)}\) such that

- `S.extension.rightHom (f x) = rootSL2Hom q M α (projection _ x)`: \(f\) lies
  over the homomorphism \(\mathrm{SL}(2, k) \to G(k)\) of the root \(\alpha\);
- `f (inl _ b) = S.extension.inl b`: \(f\) is the identity on \(K_2(k)\);
- `f (sectionMap _ (sl2Upper t)) = S.rootLift α t` and
  `f (sectionMap _ (sl2Lower t)) = S.rootLift (−α) t`, where \(-\alpha\) is
  `(chevalleySteinbergData CD .atLeastTwo).opposite α`: the sections at the
  upper and lower unitriangular matrices go to the root lifts.

## The proof

`specialLinearTwoKubotaEquiv_of` derives the statement from
`RankOneRootSL2HomBijectiveStatement` (module
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverRankOne`), taken as the
hypothesis `hB`, and the Library's theorem `rootKubotaRestriction` (module
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestrictionProof`), which
proves `RootKubotaRestrictionStatement`:

1. `rootKubotaRestriction S α` gives a homomorphism
   \(f_0\colon\)`KubotaCover (rootKubotaSymbol Q α)`\(\;\to E\) with all four
   properties of the statement.
2. `hB` makes `rootSL2Hom q M α` bijective. Its two hypotheses hold here:
   \(\pi \gg d = 𝟙 \gg 𝟙 = 𝟙\) is an isomorphism (`Category.comp_id`), and
   `q.pinning` is a split pinning of \(C = \mathrm{SL}_2\), so it has exactly
   two roots by `SpecialLinear.card_rootIndex_fin_two` (module
   `Langlands.GroupScheme.Reductive.SpecialLinearTwoRootCount`).
3. \(f_0\) is a homomorphism from Kubota's cover, the extension of
   \(\mathrm{SL}(2, k)\) by \(K_2(k)\) defined by the cocycle
   `kubotaCocycle (rootKubotaSymbol Q α)`, to the extension `S.extension` of
   \(G(k)\) by \(K_2(k)\); it is the identity on \(K_2(k)\) and lies over the
   bijection `rootSL2Hom q M α`. By the short five lemma
   `NormalizedTwoCocycle.Extension.bijective_of_groupExtension` (module
   `Langlands.GroupTheory.CocycleExtensionBijective`) it is bijective, and
   \(f\) is the isomorphism `NormalizedTwoCocycle.Extension.mulEquivOfGroupExtension`
   built from it, whose underlying map is \(f_0\). The four properties of
   \(f\) are therefore those of \(f_0\).

The final theorem `specialLinearTwoKubotaEquiv` applies
`specialLinearTwoKubotaEquiv_of` to the Library's proof
`SplitK2Cover.rankOneRootSL2HomBijective` (module
`Langlands.Covering.BrylinskiDeligne.RankOneRootSL2HomBijectiveProof`) of
`RankOneRootSL2HomBijectiveStatement`. It has no hypothesis.

## Sources

- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
  K₂*, Publ. Math. IHÉS 94 (2001), 5–85 (`brylinski-deligne-2001-central-extensions`):
  §11.1, formulas (11.1.4)–(11.1.5), printed pp. 72–73 (PDF pp. 68–69), the
  section \(s[n]\) over the torus and Steinberg's cocycle
  \(c(\alpha^\vee(a), \alpha^\vee(b)) = Q(\alpha^\vee)\{a, b\}\), which make the
  restriction of a cover to the \(\mathrm{SL}_2\) of a root a cover of
  \(\mathrm{SL}(2, k)\) with cocycle a power of the symbol; and §12.1 with
  Proposition 12.2, printed p. 78 (PDF p. 74), central extensions of
  \(\mathrm{SL}(2)\) by \(K_2\).
- T. Kubota, *Topological covering of SL(2) over a local field*, J. Math. Soc.
  Japan 19 (1967), 114–121 (`kubota-1967-topological-covering-sl2`): the factor
  set \(a(\sigma, \tau) = (x(\sigma), x(\tau))(-x(\sigma)^{-1}x(\tau), x(\sigma\tau))\),
  formula (2), printed p. 114 (PDF p. 1), which defines `KubotaCover` for a
  Steinberg symbol in place of the Hilbert symbol.

The proof above does not follow a printed argument step by step: it combines
the two Library statements with the five lemma and the root count.
