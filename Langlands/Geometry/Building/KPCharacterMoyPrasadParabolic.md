# Parabolic factorization of the character-defined Moy–Prasad groups

The module `Langlands.Geometry.Building.KPCharacterMoyPrasadParabolic` states
`CharacterMoyPrasadParabolicStatement`. This is Moy–Prasad 1996, Theorem 4.2,
for the character-defined filtration on the reduced building, together with
the small open normal subgroups used in Theorem 2.2 of the same paper.

## Setting

The data are a nonarchimedean local field `F` of any characteristic, an affine
group scheme `G` over `F`, and parahoric building data `P` satisfying
`P.SatisfiesApartmentAxioms` (`hP`). `P` supplies connected reductivity and a
maximal `F`-split torus `S`. There are no further hypotheses.

The groups are those of the module `KPCharacterMoyPrasad`:

* `Zf = P.characterCentralizerFiltration hP`, the filtration of `Z_G(S)(F)`
  obtained from the character-defined groups of a special apartment over the
  maximal unramified extension;
* `P.characterMoyPrasad hP y r`, the weak group `G_{y,r}` at a point `y` of
  the reduced building `P.ReducedBuilding`;
* `P.characterMoyPrasadPlus hP y r = ⨆_{s > r} G_{y,s}`, the strict group
  `G_{y,r+}`.

The statement evaluates them at `y = g · x`, where `x : P.Apartment` is a
point of the standard apartment and `g ∈ G(F)`. Every point of the reduced
building has this form. The apartment of `g S g⁻¹` is the `g`-translate of the
standard one. Write `K x g r = G_{g·x,r}` and `Kplus x g r = G_{g·x,r+}`.

The module `KPCharacterMoyPrasad` also states, as
`CharacterMoyPrasadDescentStatement`, that for every special-torus apartment
lift these groups at apartment points are the inverse images of the
corresponding groups over the maximal unramified extension. The present
statement concerns the groups on the reduced building and does not use that
comparison.

## Statement

The statement has two conjuncts.

1. `HasMoyPrasadParabolicDecomposition Zf K Kplus` (module
   `KPMoyPrasadParabolic`). Take any two semistandard parabolic triples `p`
   and `q` with equal Levi `M ⊇ Z_G(S)` whose parabolics meet in the Levi.
   There is a generic cocharacter `ν` and a set `J` of simple roots with
   `p = P_J(ν)` and `q = P_{-J}(-ν)`, the Levi `M = M_J(ν)` and the radicals
   `N = U_J(ν)` and `V = U_{-J}(-ν)`. For every apartment point `x`, there is
   a Levi apartment point `xM` with the same root valuations on the roots of
   `M`. For all `g ∈ G(F)`, put `c = MulAut.conj g`:
   * for weak depth `r > 0`, multiplication in either order
     `(K ∩ c V)(K ∩ c M)(K ∩ c N) → K` or `(K ∩ c N)(K ∩ c M)(K ∩ c V) → K`
     is a homeomorphism onto `K = K x g r`. The factors are
     `K ∩ c M = c(M_{xM,r})`, `K ∩ c N = c(N_{x,r})` and `K ∩ c V = c(V_{x,r})`.
     Here `M_{xM,r}` is the Levi group `Zf.leviMoyPrasad` at `xM`, generated
     by the same centralizer filtration and the Levi root subgroups. The groups
     `N_{x,r}` and `V_{x,r}` are `standardRadicalDepth`. They are generated
     by the depth-`r` root subgroups of the positive roots (for `ν`,
     respectively `-ν`) outside the Levi. For a multipliable root `a` both `a`
     and `2a` contribute, and no independent coordinates are claimed for this
     overlap;
   * for strict depth at every `r ≥ 0`, the same holds for
     `Kplus x g r`, with factors the unions over `s > r` of the depth-`s`
     factors.

   No factorization is asserted at weak depth `0`.

2. For every `x`, `g` and `r`, the groups `K x g s` with `s > r` (indexed by
   `Set.Ioi r`) satisfy `CompactOpenNormalBasis` relative to the parahoric
   `K x g 0 = G_{g·x,0}` and relative to `K x g r`. This is the predicate of
   `SmallSubgroupPredicates`. So each is compact, open, contained in and
   normal in these groups, and together they form a basis of identity
   neighbourhoods of `G(F)`. Each has positive depth, so conjunct 1 factors it
   with the same `c M`, `c N` and `c V`.

## Source and derivation

* Moy and Prasad, *Jacquet functors and unrefined minimal K-types*,
  `moy-prasad-1996-jacquet`, SHA-256
  `d05b14b4af3a903aa076866169bef1969c33b7ae93be1dd15e40912e3ab2c905`:
  §2.1, pp. 100–101 (Iwahori decomposition `J = (J ∩ N')(J ∩ M)(J ∩ N)`);
  Theorem 2.2, p. 101 (a fundamental system of open compact subgroups with
  Iwahori decomposition); §3.2, pp. 102–103 (the character-defined groups,
  the strict groups `G_{x,r+} = ⋃_{s>r} G_{x,s}`, openness and normality in
  the parahoric, and `G_{g·x,r} = g G_{x,r} g⁻¹`); Theorem 4.2, p. 106
  (Iwahori decomposition for `S ⊆ M`, `x ∈ A(S)` and `r > 0`).
* Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach*,
  `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
  Definitions 13.2.1 and 13.2.4 and Proposition 13.2.5(3),(5),(6),
  pp. 468–469, for the product description by root blocks and the Levi
  intersection.

The statement is derived. In the Moy–Prasad paper, depths are normalized on
a splitting extension; here they are in the units of the valuation of `F`, as
in `KPCharacterMoyPrasad`. The reverse order follows from the printed one by
inversion. The strict groups are increasing unions of weak ones. The
parahoric `G_{g·x,0}` is the characterization `characterMoyPrasad_zero`.
