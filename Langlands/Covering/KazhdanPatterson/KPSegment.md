# Segments of genuine representations of covers of general linear groups

This module defines the data of the segments
\([a,b]_\rho=\{\rho\nu_\rho^{a},\rho\nu_\rho^{a+1},\dots,\rho\nu_\rho^{b}\}\)
of Kaplan, Lapid and Zou, Definition 7.1 (printed p. 1082, PDF p. 42),
for a family of covers of the groups \(\mathrm{GL}_r(F)\), together
with the objects that their Proposition 7.2 refers to:

1. the ordered families \((\rho\nu_\rho^{a},\dots,\rho\nu_\rho^{b})\)
   and \((\rho\nu_\rho^{b},\dots,\rho\nu_\rho^{a})\) over the blocks of
   the block shape \((r_0,\dots,r_0)\) of \(\deg\Delta\), whose
   metaplectic tensor products are induced to form
   \(\Pi(\Delta)_\omega\) and \(\overleftarrow{\Pi}(\Delta)_\omega\);
2. the initial and terminal subsegments \([a,a+q-1]_\rho\) and
   \([a+q,b]_\rho\), and the two-block shapes of \(\deg\Delta\) along
   which Proposition 7.2 computes Jacquet modules;
3. the property of a real number \(s_0\) of being the reducibility
   exponent \(s_\rho\) of Proposition 6.10 (2), which fixes
   \(\nu_\rho=\nu^{s_\rho}\).

The module does not state Proposition 7.2, and it does not prove that
reducibility exponents exist.

## Setting

- `F` is a nonarchimedean local field:
  `[Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]`; `GeneralLinear r F` carries the
  Library's topology.
- For segments: `A` is a commutative group,
  `σ : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) A` a family of
  central two-cocycles, one on each \(\mathrm{GL}_r(F)\),
  `D : ∀ r : ℕ, LocalSplitData (projection (σ r))` (module
  `LocalSplitTopology`) a family of local splittings of the projections
  over open subgroups, which give the extensions `(σ r).Extension` their
  group topologies `(D r).topology`, and
  `ε : FaithfulCoefficientCharacter A`, an injective homomorphism
  `A →* ℂˣ`. `GenuineSmoothRep (inl (σ r)) ε` (module `GenuineSmooth`)
  is the full subcategory of smooth complex representations of the
  cover `(σ r).Extension`, for the topology `(D r).topology`, on which
  each coefficient \(a\in A\) acts by the scalar \(\varepsilon(a)\).
- For the reducibility exponent: `n : ℕ` with `hn : (n : F) ≠ 0` and
  `hA : ∀ a : rootsOfUnity n F, a ^ n = 1`; a family
  `K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)`;
  `H : Fˣ →* Fˣ →* rootsOfUnity n F` and `c : ℤ`; the covers are
  `(K s).pointwiseMul (determinantTwist H c)`, the cocycle `K s`
  multiplied by \(H(\det g,\det h)^{c}\);
  `D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
  (determinantTwist H c)))` and
  `ε : FaithfulCoefficientCharacter (rootsOfUnity n F)`.

## Declarations

### Two-block families

- `blockPairFamily ha hb h x y`, for a family of types
  `T : ℕ → Sort _`, `ha : 0 < a`, `hb : 0 < b`, `h : a + b = N`,
  `x : T a` and `y : T b`: the dependent function on the two blocks of
  the Library's two-block shape
  `GeneralLinear.BlockShape.ofPair a b ha hb h : BlockShape N` (module
  `Langlands.Representation.Classification.SegmentHeadJacquetStatement`,
  block sizes `![a, b]`) with value `x` at the first block and `y` at
  the second (`blockPairFamily_zero`, `blockPairFamily_one`, by `rfl`).
  It is built with `Fin.cons`, like `twoBlocksFamily` (module
  `KPTwoCuspidalProduct`) for the shape `Shahidi.twoBlocks`. The shape
  `ofPair` is used here because its total size is any `N` with
  `a + b = N`, such as \(\deg\Delta\), while the total size of
  `Shahidi.twoBlocks r₁ r₂` is `r₁ + r₂`.

### Segments

- `KPSegment σ D ε` is a structure with fields
  - `rank : ℕ` and `rank_pos : 0 < rank`: the integer \(r_0>0\);
  - `base`: a genuine smooth representation \(\rho\) of the cover
    `(σ rank).Extension` of \(\mathrm{GL}_{r_0}(F)\), an object of
    `GenuineSmoothRep (inl (σ rank)) ε` for the topology
    `(D rank).topology`;
  - `exponent : ℝ`: a real number \(s\), standing for
    \(\nu_\rho=\nu^{s}\);
  - `start : ℤ`: the integer \(a\);
  - `length : ℕ` and `length_pos : 0 < length`: the number
    \(b-a+1>0\) of integer positions \(a,a+1,\dots,b\), so that
    \(b\) is `start + length - 1`.

  Neither irreducibility nor cuspidality of `base`, nor any property of
  `exponent`, is part of the structure. In particular `exponent` may be
  `0`, and then all positions carry the same representation: `length`
  counts positions of the presentation, and it is the number of
  elements of the set \([a,b]_\rho\) only when the twists at distinct
  positions are not isomorphic (see the comparison below).
- `Δ.degree := Δ.length * Δ.rank`, the degree
  \(\deg\Delta=r_0(b-a+1)\); `degree_pos` proves it positive.
- `Δ.shape := GeneralLinear.BlockShape.uniform Δ.length Δ.rank
  Δ.rank_pos : BlockShape Δ.degree`, the Library's block shape
  \((r_0,\dots,r_0)\) with \(b-a+1\) blocks (module
  `Langlands.Representation.Classification.Segments`); each block size
  is definitionally `Δ.rank`.
- `Δ.member i`, for `i : ℕ`: the genuine smooth representation
  \(\rho\nu^{s(a+i)}\) of the cover of \(\mathrm{GL}_{r_0}(F)\), that is
  `(kpRealPowerTwist (inl (σ r₀)) (projection (σ r₀))
  (D r₀).continuous_projection (projection_inl (σ r₀)) ε
  (s * (a + i))).obj ρ`, where `kpRealPowerTwist` (module
  `KPTwoCuspidalProduct`) is the twist \(\pi\mapsto\pi\nu^{t}\) by the
  real power \(t\) of \(\nu=|\det|\circ\mathrm{pr}\). With
  \(\nu_\rho=\nu^{s}\), this is the twist \(\rho\nu_\rho^{a+i}\),
  since \(\nu_\rho^{a+i}=\nu^{s(a+i)}\). The index `i` is any natural
  number: the indices `i < Δ.length` give the members
  \(\rho\nu_\rho^{a},\dots,\rho\nu_\rho^{b}\) of the segment, and for
  `i ≥ Δ.length` the same formula gives a twist beyond the position
  \(b\), which is not a member of the segment in general.
- `Δ.factors i = Δ.member i` and
  `Δ.factorsDown i = Δ.member (Δ.length - 1 - i)`, for
  `i : Fin Δ.shape.length` (`factors_apply`, `factorsDown_apply`, by
  `rfl`): the families \((\rho\nu_\rho^{a},\dots,\rho\nu_\rho^{b})\)
  and \((\rho\nu_\rho^{b},\dots,\rho\nu_\rho^{a})\) over the blocks of
  `Δ.shape`, with values in the genuine smooth representations of the
  covers `(σ (Δ.shape.size i)).Extension`, which are definitionally the
  cover of \(\mathrm{GL}_{r_0}(F)\). The index of these families is
  bounded by `Δ.shape.length`, which is `Δ.length`, so their values are
  members of the segment.
- `Δ.initial q hq`, for `0 < q`: the segment with the same `rank`,
  `base`, `exponent` and `start` and with `length := q`, that is
  \([a,a+q-1]_\rho\). The only hypothesis is `0 < q`: for
  `q ≤ Δ.length` this is an initial subsegment of `Δ`, and for
  `q > Δ.length` it extends `Δ` beyond the position \(b\) and is not a
  subsegment. `Δ.terminal q hq`, for `q < Δ.length`: the
  segment with `start := a + q` and `length := Δ.length - q`, that is
  the terminal subsegment \([a+q,b]_\rho\). Their degrees are
  `q * Δ.rank` and `(Δ.length - q) * Δ.rank` (`initial_degree`,
  `terminal_degree`, by `rfl`), and they add up to `Δ.degree`
  (`initial_degree_add_terminal_degree`, for `0 < q < Δ.length`).
  `initial_member` (by `rfl`) and `terminal_member` are equalities of
  twists for every index `i : ℕ`: `(Δ.initial q hq).member i =
  Δ.member i` and `(Δ.terminal q hq).member i = Δ.member (q + i)`; the
  second rewrites the real exponent \(s((a+q)+i)\) as
  \(s(a+(q+i))\). They compare members of the subsegment with members
  of `Δ` when the indices are in range, `i < q ≤ Δ.length` for the
  first and `i < Δ.length - q` for the second.
- `Δ.initialSplitShape q hq hqm`, for `0 < q < Δ.length`: the ordered
  two-block shape `ofPair` \((q r_0,(b-a+1-q)r_0)\) of \(\deg\Delta\),
  the degree of the initial subsegment first.
  `Δ.terminalSplitShape q hq hqm`: the ordered shape
  \(((b-a+1-q)r_0,q r_0)\), the degree of the terminal subsegment
  first. Both take the strict bound `q < Δ.length`, so that in them
  `Δ.initial q hq` is a proper initial subsegment. Representations of
  the covers of their blocks are paired into families over the blocks
  by `blockPairFamily`.

### The reducibility exponent

- `IsKPReducibilityExponent hn hA K H c D ε h ρ s₀`, for `h : 0 < r`, a
  genuine smooth representation `ρ` of the cover
  `(K r).pointwiseMul (determinantTwist H c)` of \(\mathrm{GL}_r(F)\)
  (topology `(D r).topology`) and `s₀ : ℝ`, says: `0 < s₀`, and for
  every real `s` the following holds. Let `B := Shahidi.twoBlocks r r h h`
  be the two-block shape \((r,r)\) of \(2r\) (module
  `Langlands.Representation.Shahidi.TwoBlocks`). For every comparison
  `m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K
  (B.size i)) H c) ((K (r + r)).pointwiseMul (determinantTwist H c))
  (MonoidHom.id _) (B.leviEmbedding F)`, every homomorphism
  `ω : Subgroup.center ((K (r + r)).pointwiseMul (determinantTwist H
  c)).Extension →* ℂˣ` and every genuine smooth representation `τ` of
  the covered Levi `leviPreimage B ((K (r + r)).pointwiseMul
  (determinantTwist H c))` satisfying
  `IsGenuineMetaplecticTensorProduct B n _ hn (D (r + r)) ε (fun i =>
  K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
  (twoBlocksFamily h h ρ (ρ ν^s)) ω τ` (module
  `GenuineMetaplecticTensorProduct`), the normalized induction
  `(kpNormalizedInduction _ (D (r + r)) hn ε B).obj τ` (module
  `GenuineParabolicFunctors`) is not irreducible exactly when
  `s = s₀ ∨ s = -s₀`. Here \(\rho\nu^{s}\) is
  `(kpRealPowerTwist … s).obj ρ`.

  The block covers in the predicate are the twisted block cocycles of
  `K (B.size i)`, which are definitionally the covers
  `(K r).pointwiseMul (determinantTwist H c)` carrying \(\rho\) and
  \(\rho\nu^{s}\), with the splittings `D r`. The predicate quantifies
  over all `m`, `ω` and `τ` and does not assert that any exist. If some
  `m`, `ω` and `τ` satisfy the hypothesis for `s = s₀`, then `s₀` is
  determined by `ρ`: a second exponent `s₁` with the property gives
  `s₀ = s₁ ∨ s₀ = -s₁`, hence `s₀ = s₁` since both are positive. This
  remark is not stated in Lean.

## Comparison with Kaplan, Lapid and Zou

References give printed pages of Kaplan, Lapid and Zou; the PDF page is
the printed page minus 1040.

- Definition 7.1 (p. 1082). A segment is the set
  \([a,b]_\rho=\{\rho\nu_\rho^{a},\dots,\rho\nu_\rho^{b}\}\), where
  \(\rho\) is an irreducible cuspidal representation of \(G_{r_0}\),
  \(r_0>0\), and \(a\le b\) are integers; \(\deg\Delta=r_0(b-a+1)\).
  `KPSegment` records a presentation of a segment, not the set: the
  representation \(\rho\) itself (not its isomorphism class), the
  exponent \(s\), the integer \(a\) and the number \(b-a+1\) of
  integer positions. Two presentations can give the same set, for
  instance \([a,b]_\rho\) and \([a-1,b-1]_{\rho\nu_\rho}\); no
  equivalence of presentations is defined here. The number of
  positions is the number of elements of the set when the twists
  \(\rho\nu_\rho^{a+i}\), \(0\le i\le b-a\), are pairwise
  non-isomorphic; the structure does not require this (for
  `exponent = 0` all positions give the same isomorphism class). For
  the segments of the source it holds, by a derived argument not
  formalized here: \(\rho\) is irreducible and \(\nu_\rho=\nu^{s}\)
  with \(s>0\), the centre of \(G_{r_0}\) contains the elements lying
  over the scalar matrices \(z^{n}\) (Lemma 4.1 (3), (4.3c),
  p. 1062), and on such an element with \(|z|\ne1\) the central
  characters of \(\rho\nu^{s i}\) and \(\rho\nu^{s j}\) differ by
  \(|z|^{n r_0 s(i-j)}\ne1\) for \(i\ne j\).
  Irreducibility and cuspidality of \(\rho\) are not built in; a
  statement about the segments of the source adds them as hypotheses,
  cuspidality in the form
  `IsKPQuasicuspidal` (module `KPTwoCuspidalProduct`), the vanishing
  of the proper Jacquet modules (KLZ §5.4, p. 1070).
- \(\nu_\rho\). After Proposition 6.10 (p. 1081) Kaplan, Lapid and Zou
  write \(\nu_\rho=\nu^{s}\) for some \(s>0\) such that
  \((\rho\times\rho\nu^{s})_\omega\) is reducible, and they prove the
  uniqueness of \(s_\rho\) in §7.1 (p. 1082), after Proposition 7.2,
  following Lapid and Mínguez, *On parabolic induction on inner forms
  of the general linear group*, Lemma A.3 (reference [22] of Kaplan,
  Lapid and Zou). Proposition 6.10 (2) asserts
  that there is a unique \(s_\rho>0\) such that, for real \(s\),
  \((\rho\times\rho\nu^{s})_\omega\) is reducible if and only if
  \(s=\pm s_\rho\). `IsKPReducibilityExponent … ρ s₀` is this
  property of \(s_0\), with the product
  \((\rho\times\rho\nu^{s})_\omega\) taken to be the normalized
  induction of any \(\tau\) satisfying the predicate
  `IsGenuineMetaplecticTensorProduct` for \((\rho,\rho\nu^{s})\) and
  \(\omega\) (the product of §5.2, p. 1069, is
  \(i_\beta\) of the metaplectic tensor product \((4.8)\), p. 1066).
  The page of the module `GenuineMetaplecticTensorProduct` shows that
  the tensor product (4.8) satisfies the predicate and gives a derived
  argument (not formalized) that for Kazhdan–Patterson covers and
  irreducible blocks the predicate determines \(\tau\) up to
  isomorphism; irreducibility is invariant under isomorphism. Kaplan,
  Lapid and Zou state the reducibility for any compatible \(\omega\)
  (Remark 4.8, p. 1065); the predicate likewise asks for the same
  \(s_0\) for all comparisons `m`, all \(\omega\) and all `τ`.
  It is a separate predicate on `s₀` and not a field of `KPSegment`, so
  that a segment can be formed before the exponent is known to have the
  property; a statement about segments in the sense of the source
  assumes `IsKPReducibilityExponent` for `Δ.base` and `Δ.exponent`.
- \(\Pi(\Delta)_\omega=(\rho\nu_\rho^{a}\times\dots\times
  \rho\nu_\rho^{b})_\omega\) and
  \(\overleftarrow{\Pi}(\Delta)_\omega=(\rho\nu_\rho^{b}\times\dots\times
  \rho\nu_\rho^{a})_\omega\) are, by §5.2 (p. 1069), the normalized
  inductions from the parabolic subgroup of type \((r_0,\dots,r_0)\) of
  the metaplectic tensor products of these sequences; their inputs are
  `Δ.shape` with `Δ.factors` and `Δ.factorsDown`.
- Proposition 7.2 computes the Jacquet modules of \(Z(\Delta)_\omega\)
  and \(L(\Delta)_\omega\) along the parabolic subgroups of type
  \((t,\deg\Delta-t)\), \(0\le t\le\deg\Delta\). For \(t=q r_0\) with
  \(0<q<b-a+1\), the module of \(Z(\Delta)_\omega\) is
  \((Z([a,a+q-1]_\rho)\otimes Z([a+q,b]_\rho))_\omega\), on the shape
  `Δ.initialSplitShape q` with the subsegments `Δ.initial q` and
  `Δ.terminal q`; the module of \(L(\Delta)_\omega\) for \(t=t_0r_0\) is
  \((L([b-t_0+1,b]_\rho)\otimes L([a,b-t_0]_\rho))_\omega\), which for
  \(q=b-a+1-t_0\) is on the shape `Δ.terminalSplitShape q` with
  `Δ.terminal q` and `Δ.initial q`. The cases \(t=0\) and
  \(t=\deg\Delta\) concern the trivial parabolic subgroup \(G\) itself
  and are not covered by these shapes.
- The contragredient segment \(\Delta^\vee=[-b,-a]_{\rho^\vee}\) of
  Definition 7.1 is not defined here.

The linear analogue in the Library is `PadicField.TopologicalData.Segment`
(module `Langlands.Representation.Classification.Segments`), which
records a supercuspidal representation of \(\mathrm{GL}_r\) and a
length and uses \(\nu\) itself in place of \(\nu_\rho\), with initial
and terminal subsegments in the module
`Langlands.Representation.Classification.SegmentHeadJacquetStatement`.

### Generality

The segment declarations are made for an arbitrary family `σ` of
central cocycles with values in a commutative group `A` and arbitrary
local splittings `D`; the reducibility exponent is made for an
arbitrary family `K` with values in `rootsOfUnity n F`, an arbitrary
`H` and an arbitrary `c`. These hypotheses do not fix the
Kazhdan–Patterson covers.

Kaplan, Lapid and Zou, §4.1 (printed pp. 1061–1063), define the cover
\(G_s\) of \(\mathrm{GL}_s(F)\) with parameter \(c\) by
\(\sigma^{(c)}=\sigma^{(0)}\cdot(\det,\det)_n^{c}\), where
\(\sigma^{(0)}\) comes from the cocycle on \(\mathrm{SL}_{s+1}(F)\)
whose Steinberg symbol is \((\cdot,\cdot)_n^{-1}\); their Lemma 4.1
(1) and their block formula (4.3a) (p. 1062) are those of the cocycle
that Banks, Levy and Sepanski, §3 (printed p. 146), define with a
determinant correction. For these covers one takes for `H` the
`n`-th Hilbert symbol `KTheory.hilbertNormResiduePairing hζ` or its
inverse (for `hζ : (primitiveRoots n F).Nonempty`; the usual
normalizations of the Hilbert symbol differ by inversion), for `K s`
the Library's `steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` (module
`SteinbergPushout`), where `hc s` says that the kernel of
`typeASteinbergProjection s F` is central and
`ψ s : (typeASteinbergProjection s F).ker →* rootsOfUnity n F` sends
each `typeASteinbergDefect α x y` to `H⁻¹ x y`, and for `σ s` the
cocycle `(K s).pointwiseMul (determinantTwist H c)`.
`steinbergKPCocycle_equiv` identifies the extension of `K s` with that
of `kpPullbackCocycle (steinbergPushoutCocycle (hc s) (ψ s)) H 0`, and
`kpPullbackCocycle_apply` (module `Pullback`) writes that cocycle as
the Banks–Levy–Sepanski corrected cocycle for the Steinberg symbol
\(H^{-1}\) times the trivial `determinantTwist H 0`; so `K s` defines
the cover given by \(\sigma^{(0)}\). By `powerBruhatKPCocycle_apply`
(module `CorootConjugation`), `σ s` agrees pointwise with
`steinbergKPCocycle (hc s) (ψ s) n hn hA H c`. In the source the covers
split over open subgroups (Kazhdan and Patterson, Proposition 0.1.2,
printed p. 42, and the lift for \(\mathrm{SL}\) on printed p. 43); the
splittings `D s` are inputs here, and the module does not construct
them for the covers `σ s`.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659): §4.1, printed
pp. 1061–1062 (PDF pp. 21–22); (4.8), printed p. 1066 (PDF p. 26);
the Bernstein–Zelevinsky product, §5.2, printed p. 1069 (PDF p. 29);
cuspidality, §5.4, printed p. 1070 (PDF p. 30); Proposition 6.10 and
the choice of \(\nu_\rho\), printed p. 1081 (PDF p. 41); Definition
7.1, Proposition 7.2 and the uniqueness of \(s_\rho\), §7.1, printed
p. 1082 (PDF p. 42).

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
J. reine angew. Math. 507 (1999),
[doi:10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131):
the determinant-corrected cocycle, §3, printed p. 146 (PDF p. 16).

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
[doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770):
Proposition 0.1.2, printed p. 42 (PDF p. 9), and printed p. 43 (PDF
p. 10), used only in the remark on local splittings.
