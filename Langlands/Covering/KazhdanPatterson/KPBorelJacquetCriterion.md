# A Borel Jacquet criterion for subrepresentations of genuine principal series

Let `V(R) = (R.principalSeries hn).obj` be the genuine normalized principal
series of a Kazhdan–Patterson cover of `GL_r` attached to an inducing datum
`R : KPPrincipalSeriesCharacter σ D ε`, and let `J` be the normalized Jacquet
module for the covered Borel subgroup. In Lean this is
`(trivialRadicalCharacter (kpParabolicTriple σ D hn (BlockShape.singletons r))).normalizedLocalizationFunctor`.
For a subrepresentation `X` of `V(R)`, `J(X)` means the subrepresentation
`localizedSubrep` of `J(V(R))` (the module
`Langlands.Representation.Jacquet.LocalizedSubrepresentations`).

The file proves a criterion for the inclusion `B ≤ A` of two subrepresentations
`A ≤ B` of `V(R)` when the central character of `R` is regular. Two results of
Kazhdan–Patterson are taken as hypotheses: Proposition I.2.1
(`KPPrincipalBorelJacquetStatement`) and Lemma I.2.7
(`KPPrincipalBorelAdjunctionStatement`). The file does not prove either.

## Contents

- `subsingleton_of_torusInduction_subquotient`: a genuine subquotient of a
  representation normalized-induced from the covered torus is zero when its
  normalized Borel Jacquet module is zero.
- `le_of_localizedSubrep_le`: if `Y ≤ Y'` are subrepresentations of `V(R)` and
  `J(Y') ≤ J(Y)`, then `Y' ≤ Y`.
- `kpBorelJacquet_splitting` (hypothesis: Proposition I.2.1). Suppose `R` has
  regular central character `ω`. Fix lifts `g w` of the permutation matrices,
  and let `C_w` be the space of `J(V(R))` on which the centre of the covered
  torus acts by the Weyl twist `kpWeylTwist σ (hg w) ω`. Then every
  subrepresentation `S` of `J(V(R))` is `⨆ w, S ⊓ C_w`, and every `C_w` is
  irreducible.
- `kpBorelJacquet_le_and_ker_inf_eq_bot` (hypotheses: Proposition I.2.1 and
  Lemma I.2.7). Let `f : V(R) → V(R')` be an intertwiner such that the central
  character of `R'` is the `w`-twist of `ω`. If `f v ≠ 0` for some `v ∈ X`,
  then `C_w ≤ J(X)` and `ker J(f) ⊓ C_w = ⊥`.
- `le_of_kpBorelJacquetCriterion` (hypotheses: Proposition I.2.1 and
  Lemma I.2.7). Let `A ≤ B` be subrepresentations of `V(R)` with `ω` regular.
  Suppose that for every Weyl element `w` there are a lift `g` of `w`, a datum
  `R'` whose central character is the `w`-twist of `ω`, and an intertwiner
  `f : V(R) → V(R')`, with one of the following:
  - `f` is nonzero on `A`;
  - `f` is nonzero and vanishes on `B`.

  Then `B ≤ A`.

## Proofs

**Detection.** Pull a nonzero genuine subquotient of the principal series back
to the standard Levi data. By `kpAmbientInductionIso` and
`kpLeviJacquet_identityIso` it becomes a subquotient of a Levi Jacquet module
of a representation induced from a cuspidal torus representation. Every torus
representation is cuspidal, since the empty root set has no proper subsets. The
uniform detection theorem `kpUniformJacquet_detects_nontrivial`, which is
Bernstein–Zelevinsky's detection of nonzero representations by Jacquet modules,
then gives a nonzero Borel Jacquet module. `kpAmbientJacquetIso` identifies this
module with the normalized Jacquet module in the statement. For
`le_of_localizedSubrep_le`, the subquotient `Y'/Y` is genuine
(`GenuineSmoothRep.property_of_subquotient`). Its Jacquet module vanishes by
`subsingleton_localization_subquotient`, because every compact subset of the
lifted unipotent radical is contained in a compact subgroup of it
(`kpBorelRadical_isLimitOfCompactSubgroups`), which is the hypothesis that
lemma takes. So `Y'/Y` is zero.

**Splitting.** Proposition I.2.1 gives a filtration of `J(V(R))` whose graded
pieces are the torus representations of the Weyl pullbacks `R.weylTwist`.
Each piece is irreducible (`isIrreducible_smoothInduced_lagrangian`, the
Stone–von Neumann theorem). The centre acts on each piece by the twisted central
character (`smoothInduced_lagrangian_apply_of_mem_center` and
`centralCharacter_weylTwist`). Regularity makes the twists pairwise distinct
(`eq_of_kpWeylTwist_eq_kpWeylTwist`). The filtration lemma
`CentralCharacterSplitting.splitting_of_distinct_centralCharacters` then turns
the filtration into the decomposition of every subrepresentation and identifies
each `C_w` with a graded piece.

**Image of `X`.** Let `W = f(X) ≤ V(R')`, which is nonzero. `V(R')` is
admissible, since the torus representation is finite-dimensional
(`finiteDimensional_smoothInduced_lagrangian`) and normalized induction keeps
admissibility (`isAdmissible_kpNormalizedInduction`). So `W` is admissible
(`isAdmissible_of_injective`). Its inclusion into `V(R')` is a nonzero map, so
by Lemma I.2.7 the torus representation of `R'` embeds in `J(W)`. Take a nonzero
vector `t` of that torus representation. The image `y` of `t` in `J(V(R'))` is
nonzero, because the Jacquet functor keeps injectivity
(`normalizedLocalizationFunctor_map_injective`). The centre acts on `y` by the
central character of `R'`, which is the `w`-twist of `ω`. By
`localizedSubrep_mapIntertwining`, `y` lies in `J(f)(J(X))`.

The splitting of `J(X)`, irreducibility of `C_w` and the general lemma
`le_and_ker_inf_eq_bot_of_map` (the module
`Langlands.Representation.Exponents.CentralCharacterIndependence`) then give
`C_w ≤ J(X)` and `ker J(f) ⊓ C_w = ⊥`.

**Criterion.** By `le_of_localizedSubrep_le` it suffices to show
`J(B) ≤ J(A)`. Lifts of all Weyl elements exist by `projection_surjective`.
Since `J(B) = ⨆ w, J(B) ⊓ C_w`, it is enough to treat each `w`. Twists by two
lifts of the same Weyl element agree (`kpWeylTwist_eq`).

- If `f` is nonzero on `A`, then `C_w ≤ J(A)`.
- If `f` is nonzero and vanishes on `B`, then `J(B) ≤ J(ker f) ≤ ker J(f)`
  (`localizedSubrep_mono`, `localizedSubrep_ker_le`). Applying the previous
  result to `X = V(R)` gives `J(B) ⊓ C_w = ⊥`.

## Origin

Kazhdan and Patterson prove Theorem I.2.9 through Borel Jacquet modules. Two
intertwiners with the same kernel are compared through the central-character
pieces of the Jacquet module of the principal series. The criterion is that
argument isolated as a statement about two subrepresentations. Its inputs are
Proposition I.2.1, Lemma I.2.7 and Bernstein–Zelevinsky's detection of nonzero
representations by Jacquet modules.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See Proposition I.2.1, p. 61 (PDF p. 28), Lemma I.2.7, p. 71 (PDF
p. 38), and the proof of Theorem I.2.9, pp. 72–73 (PDF pp. 39–40).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive
p-adic groups I*, Ann. Sci. ÉNS 10 (1977), §2 (Jacquet modules of induced
representations and detection of nonzero representations). Literature ID
`bernstein-zelevinsky-1977-induced-i`.
