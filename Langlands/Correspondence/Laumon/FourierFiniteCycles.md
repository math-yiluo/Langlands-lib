# Vanishing cycles of the Fourier transform at a finite target point

The module states Laumon (1987), (2.3.2), Proposition (2.3.2.1)(i)–(iii) and
Corollaire (2.3.2.3)(i)–(ii), printed pp. 159–160, for the arithmetic Fourier
transform of `FourierRealization` with `ℚ̄_ℓ` coefficients. The two propositions are
`FourierFiniteVanishingCyclesStatement` and `FourierFiniteCycleRankStatement`, the
statements of the row `FourierFiniteCycles`. The other declarations of the module
construct the source point at infinity on the finite chart, the comparison of the
transform with the direct image of the kernel on the target trait, and the restriction
of vanishing cycles to the point at infinity. The module states the results and does
not prove them.

## Laumon's statements

Laumon (2.3.1), printed p. 157, fixes a nontrivial character `ψ`, a perverse sheaf
`K` on `A = 𝔸¹_k` and its Fourier transform `K'`, which is perverse on `A'`. Let
`U'` be the open of `A'` where `K'` is lisse, `S' = A' − U'` (the non-lisse locus),
and `F'` the lisse sheaf `𝓗⁻¹(K')|U'`. For `s' ∈ S'`, let `A'_{(s')}` be the
henselization of `A'` at `s'`, `η'` its generic point and `G_{η'}` the Galois group of
`η'`.

- (2.3.2), pp. 159–160. The distinguished triangle
  `sp^*(K'|s̄') → K'|η̄' → RΦ_{η̄'}(K') →` of SGA 7 XIII (1.4.2.2) gives a long exact
  sequence of `G_{η'}`-modules. Since `K'` is perverse it reduces to the exact sequence
  `0 → 𝓗⁻¹(K'_{s̄'}) → F'_{η̄'} → R⁻¹Φ_{η̄'}(K') → 𝓗⁰(K'_{s̄'}) → 0`, all other terms
  being zero. Laumon also considers the vanishing cycles `RΦ_{η̄'}(B)` of the zero
  extension `B` to `D × A'_{(s')}` of `pr^*K ⊗ 𝓛_ψ(x·x')`, shifted by `[1]`, for the
  projection `pr' : D × A'_{(s')} → A'_{(s')}` (SGA 7 XIII (2.1.1)), where `D ⊃ A` is the
  projective line.
- Proposition (2.3.2.1). (i) The restriction of `RΦ_{η̄'}(B)` to `A × s̄'` is zero.
  (ii) For every `i ≠ −1` the stalk `R^iΦ_{η̄'}(B)_{(∞, s̄')}` is zero. (iii) There is an
  isomorphism of `G_{η'}`-modules `R⁻¹Φ_{η̄'}(K') ≅ R⁻¹Φ_{η̄'}(B)_{(∞, s̄')}`,
  functorial in the perverse sheaf `K`.
- Proof. The sheaf `𝓛_ψ(x·x')` is lisse on `A × A'`, so (i) follows from SGA 4½
  *Th. finitude* (2.16). SGA 7 XIII (2.1.7.1) then gives canonical isomorphisms of
  `G_{η'}`-modules `R^iΦ_{η̄'}(K') ≅ R^iΦ_{η̄'}(B)_{(∞, s̄')}` for all `i`, whence (ii)
  and (iii).
- Corollaire (2.3.2.3). The rank of the `G_{η'}`-module `R⁻¹Φ_{η̄'}(B)_{(∞, s̄')}` is
  (i) `r((F_{η̄∞})_1) − s((F_{η̄∞})_1 ⊗ 𝓛(x·s')_{η̄∞})` if `s' ≠ 0'`, and
  (ii) `r((F_{η̄∞})_{[0,1[}) − s((F_{η̄∞})_{[0,1[})` if `s' = 0'`. Here `F = 𝓗⁻¹(K)` on
  the open where `K` is lisse, `F_{η̄∞}` is its local monodromy at `∞`, and the indices
  are slope parts. Laumon deduces this from the exact sequence and Proposition
  (2.3.1.1).

## Conventions

- The coefficients are `Λ = Profinite.padicAlgClRingObj ℓ`, the condensed ring of
  `ℚ̄_ℓ`, for a finite field `k` and a prime `ℓ ≠ char k`. The inputs `K` are bounded
  constructible complexes on `A = (fourierLine k).left`, and `K'` is
  `(boundedConstructibleArithmeticFourier k ℓ ψ).obj K`.
- A complex is perverse when its Weil realization `weilRealization` satisfies
  `WeilComplex.IsCurvePerverse`. A lisse sheaf `F` is perverse when placed in degree
  `−1`, so `𝓗⁻¹` carries the generic stalk, as in Laumon.
- Laumon's `B` is the Library's `finiteFourierShiftedKernel ℓ ψ K`, the zero extension
  `B_K` of `FourierRealization` shifted by `[1]`, on `D × A'`. Its pullback to the
  arithmetic chart `(D × A') ×_{A'} S_a` is `finiteFourierChartKernel ℓ ψ a K` of
  `KernelAcyclicity`, and its vanishing cycles on the strict chart are
  `finiteFourierChartVanishingCycles ℓ ψ a K`.
- A finite target point is given by a finite field `κ ⊃ k` and `a ∈ κ`. The trait
  `S_a = Spec (endRing κ)` maps to `A'` by `finiteFourierTargetTrait k κ a`, with
  coordinate `x' = a + t`. Here `endRing κ` is the ring of the power series in `κ⟦t⟧`
  that lie in the separable closure of `κ(t)`, and `EndTraitHenselizationStatement` of
  `Traits` states that it is the henselization of `κ[t]` at `t`. For `κ = k(s')` this is
  Laumon's henselian trait at `s'`, and `Gal(endGenericClosure κ/endField κ)` is
  `G_{η'}`. For a larger `κ` the fraction field `endField κ` is a finite unramified
  extension of that of `k(s')`, and the group is an open subgroup of `G_{η'}`.
- The strict trait is `S^nr = Spec (endStrictRing κ)`, with the map
  `endStrictRingHom κ`. Its geometric special point `s̄` has residue field
  `strictResidueRing κ`, an algebraic closure of `κ`. A chart `f : X ⟶ S_a` has the
  strict chart `X^nr = strictChart (endStrictRingHom κ) f` of `NearbyCycles` and the
  vanishing cycles of `VanishingCycles` on its special fibre. On the identity chart
  `𝟙 : S_a ⟶ S_a` the vanishing cycles of `K'|_{S_a}` are Laumon's `RΦ_{η̄'}(K')`.
- Laumon states (2.3.2.1) for the points `s' ∈ S'`. The module states it for every
  `a`. At a point of `U'` the complex `K'` is lisse after a shift, so `RΦ_{η̄'}(K')` is
  zero, and Laumon's proof identifies the stalk of `RΦ(B)` at `(∞, s̄')` with it.

## The point at infinity

Write `p = finiteFourierProjection k : D × A' ⟶ A'` for the proper projection of the
compactified transform, the map `g` of `fourierProjectionCompactification k`, and
`b = finiteFourierTargetTrait k κ a`.

- `finiteFourierInfinity k` is the section `∞ × A'` of `p`, the point at infinity
  `ProjectiveLine.infinity` of the relative projective line over `A'`.
  `finiteFourierInfinity_comp` proves that it is a section of `p`.
- `finiteFourierInfinitySection k a : S_a ⟶ (D × A') ×_{A'} S_a` is its base change,
  and `finiteFourierInfinityPoint k a` is its value `(∞, a)` at the closed point
  `Spec κ` of `S_a`. `finiteFourierInfinityPoint_comp` proves that `(∞, a)` lies over
  the closed point of `S_a`.
- `finiteFourierInfinityStrictPoint k a` is the geometric point `(∞, s̄)` of the
  special fibre `D × s̄` of the strict finite chart. It is `rationalStrictChartPoint`
  of `NearbyCycles` applied to `(∞, a)`. `finiteFourierTargetPoint κ` is the geometric
  point `s̄` of the special fibre of the identity chart, obtained in the same way from
  the closed point of `S_a`.
- `finiteFourierChartMap k a`, `finiteFourierChartSpecialMap k a` and
  `finiteFourierChartModelMap k a` are the maps of strict charts, of special fibres
  and of nearby-cycles models induced by the projection
  `fourierTraitProjection p b : (D × A') ×_{A'} S_a ⟶ S_a`, from the finite chart to
  the identity chart. They are `strictChartMap`, `strictChartSpecialMap` and
  `traitNearbyModelMap` of `IsolatedNearbyCycles`. The map `c = finiteFourierChartMap k a`
  is the base change of `p` to `S^nr` and is proper.
- `finiteFourierInfinityStrictPoint_comp` proves that `(∞, s̄)` maps to `s̄` under the
  special-fibre map `c_s`. `finiteFourierTargetChart_comp` proves that on the identity
  chart the structure map `e : strictChart (𝟙) ⟶ S^nr`, followed by
  `fourierStrictTargetMap b : S^nr ⟶ A'`, equals the chart projection followed by `b`.
  The map `e` is the base change of the identity of `S_a`, hence an isomorphism.

## The comparison and the restriction

- `finiteFourierTargetComplex ℓ ψ a K` is the pullback `K'|_{S_a} = Lb^* K'`, and
  `finiteFourierTargetVanishingCycles ℓ ψ a K` is its vanishing cycles on the identity
  chart, Laumon's `RΦ_{η̄'}(K')`. `finiteFourierTargetComplexMap`,
  `finiteFourierShiftedKernelMap` and `finiteFourierChartKernelMap` are the maps of
  these complexes, of `B_K[1]` and of the chart kernel induced by a morphism
  `g : K ⟶ K'` of inputs.
- `finiteFourierTargetComparison ℓ ψ a K` is a map from the strict pullback of
  `K'|_{S_a}` on the identity chart to `Rc_* B^nr`, where `B^nr` is the strict pullback
  of the chart kernel. It is, in order: the composition isomorphisms of `L(·)^*`, which
  use `finiteFourierTargetChart_comp`; `Le^*` of the trait restriction
  `finiteFourierTraitRestrictionMap ℓ ψ κ a K : L(b^nr)^* K' ⟶ Rπ_* Y` of
  `FourierTraitRestriction`, with `π = c ≫ e` the strict projection
  (`strictChartMap_structure`) and `Y` the pullback of `B_K[1]` to the strict chart;
  the composition isomorphism `R(c ≫ e)_* ≅ Re_* Rc_*`; the counit of `Le^* ⊣ Re_*`;
  and `Rc_*` of the composition isomorphism `Y ≅ B^nr`. The trait restriction map is
  the proper base change of `FourierTraitRestriction`, and the counit is invertible
  because `e` is an isomorphism.
- `FiniteFourierExchangeThird ℓ ψ a K` is the type of maps
  `Φ(Rc_* B^nr) ⟶ Rc_{s*} Φ(B^nr)`, from the vanishing cycles on the identity chart to
  the direct image of those on the finite chart. These are the third components of
  morphisms of vanishing-cycles triangles along `c`.
- `finiteFourierStalkRestriction ℓ T ψ a K t` is the restriction
  `RΦ_{η̄'}(K') ⟶ RΦ(B^nr)_{(∞, s̄)}` at the geometric special points. Given vanishing-cycles maps
  `T` on the identity chart (`VanishingCyclesMaps` of `VanishingCycles`) and a map
  `t : FiniteFourierExchangeThird ℓ ψ a K`, it is

  ```
  Ls̄^* Φ(K'|_{S_a}) ⟶ Ls̄^* Φ(Rc_* B^nr) ⟶ Ls̄^* Rc_{s*} Φ(B^nr)
    ≅ L(∞, s̄)^* Lc_s^* Rc_{s*} Φ(B^nr) ⟶ L(∞, s̄)^* Φ(B^nr).
  ```

  The arrows are: `Ls̄^*` of `T.map` applied to `finiteFourierTargetComparison`;
  `Ls̄^*` of `t`; `leftDerivedUpperStarCompOfEq` for
  `finiteFourierInfinityStrictPoint_comp`; and the counit of `Lc_s^* ⊣ Rc_{s*}` at
  `(∞, s̄)`. The special fibre of the identity chart is the point `s̄`, so the stalk at
  `s̄` of `Rc_{s*} Φ(B^nr)` is `RΓ(D × s̄, Φ(B^nr))`. The last arrow restricts these
  global sections to the stalk at `(∞, s̄)`.
- `pointComplexMap` applies to a map of complexes on a point the construction of the
  stalk coefficient complex `pointStalkComplex` of `NearbyCycleContinuity`: the direct
  image to `Spec ℤ` followed by the derived coefficient sections. On these complexes
  `rationalPointStalkAction` of `NearbyCycleContinuity` is the action of the Galois
  group `Gal(endGenericClosure κ/endField κ)` of `S_a` at the lift of a rational special
  point.

## The conditions

The module splits the conditions at one input `K` into two predicates.

- `IsFiniteFourierExchangeThird ℓ ψ a K t` says that `t` is the third component of a
  morphism `θ` of vanishing-cycles triangles along `c` that is a proper exchange in the
  sense of `IsVanishingCyclesProperExchange` of `VanishingCycles`, for the morphism of
  models `finiteFourierChartModelMap k a`, its special-fibre square and the complex
  `B^nr`. Its first component `Li^* Rc_* B^nr ⟶ Rc_{s*} Li^* B^nr` is the base change
  map of the special-fibre square, and its second component
  `Ψ(Rc_* B^nr) ⟶ Rc_{s*} Ψ(B^nr)` is the proper exchange of nearby cycles of
  SGA 7 XIII (2.1.7.1).
- `IsFiniteFourierStalkComparison ℓ ψ a S T t K` takes vanishing-cycles maps `S` on
  the finite chart, `T` on the identity chart and a family `t` of third components. It
  is the conjunction of five clauses.
  1. `RΦ(B^nr)` restricted to the open `A × s̄` of `D × s̄`
     (`finiteFourierAffineSpecialOpen` of `KernelAcyclicity`) is zero. This is
     Laumon's (2.3.2.1)(i). It is also the conclusion of
     `FiniteFourierChartAcyclicityStatement` of `KernelAcyclicity`. It is repeated here
     because the row asks for the support of `RΦ` together with the comparison.
  2. `IsFiniteFourierExchangeThird ℓ ψ a K (t K)`.
  3. `finiteFourierStalkRestriction ℓ T ψ a K (t K)` is an isomorphism.
  4. For every `σ` in the Galois group of `S_a`, `pointComplexMap` of the restriction
     intertwines the actions `rationalPointStalkAction` of `σ`: the action on the
     stalk of `RΦ(B^nr)` at `(∞, s̄)` is induced by `S.act` at the chart kernel and the
     rational point `(∞, a)`, and the action on `RΦ_{η̄'}(K')` at `s̄` by `T.act` at
     `K'|_{S_a}` and the closed point of `S_a`.
  5. The restriction is natural in `K`. For `g : K ⟶ K₂`, the restriction at `K`
     followed by `L(∞, s̄)^*` of `S.map` of the pulled-back `finiteFourierChartKernelMap g`
     equals `Ls̄^*` of `T.map` of the pulled-back `finiteFourierTargetComplexMap g`
     followed by the restriction at `K₂`.

The maps `S`, `T` and `t` are existential in the statement. The vanishing cycles of
`VanishingCycles` are chosen cones, so the maps on them are not determined by the
triangles. `VanishingCyclesMaps.IsSystem` states that `S` and `T` are functorial and
equivariant and compatible with changes of coefficients and of generic fibre. The third
component of a morphism of triangles is not unique either, so the statement asks for
one family `t` that satisfies all the clauses.

## The statements

`FourierFiniteVanishingCyclesStatement` quantifies over a finite field `k`, a prime
`ℓ` with `ringChar k ≠ ℓ`, a character `ψ : k → ℚ̄_ℓ^×`, a finite field `κ` over `k`
and `a ∈ κ`. It asserts two things.

- For every `K` whose Weil realization is perverse, the cohomology modules
  `pointStalkCohomology` of the stalk of `RΦ(B^nr)` at `(∞, s̄)` vanish in all degrees
  `n ≠ −1`, and so do those of the stalk of `RΦ_{η̄'}(K')` at `s̄`. The first is
  Laumon's (2.3.2.1)(ii). The second is the concentration given by the exact sequence
  of (2.3.2).
- There are vanishing-cycles maps `S` and `T` on the two charts with
  `S.IsSystem` and `T.IsSystem`, and a family `t` of maps
  `t K : FiniteFourierExchangeThird ℓ ψ a K`, such that
  `IsFiniteFourierStalkComparison ℓ ψ a S T t K` holds for every bounded
  constructible `K`. By clause 3 the restriction is an isomorphism of complexes, so its
  degree `−1` part is Laumon's isomorphism (2.3.2.1)(iii). Clauses 4 and 5 are its
  compatibility with `G_{η'}` and its functoriality in `K`.

The statement is true as stated.

- Clause 1 holds for every bounded constructible `K`, by Laumon's argument. On
  `A × S^nr` the complex `B^nr` is the pullback of `pr^*K ⊗ 𝓛_ψ(x·x')[1]` along the
  base change from `A'` to the strict trait `S^nr`. The first factor is pulled back
  from `A` over the field `k`, hence locally acyclic relative to `S^nr` by SGA 4½
  *Th. finitude* (2.16), and the second is lisse.
- Clause 3 holds for every bounded constructible `K` and every `t` satisfying clause 2.
  The trait restriction map is an isomorphism by proper base change. `T.map` preserves
  isomorphisms because `T` is functorial. The base change map and the proper exchange
  of nearby cycles are isomorphisms for the proper map `c` (SGA 7 XIII (2.1.7.1)), so
  the third component `t K` is an isomorphism. By clause 1, `Φ(B^nr)` is supported on
  the closed point `(∞, s̄)` of `D × s̄`, so the restriction of `RΓ(D × s̄, Φ(B^nr))` to
  that stalk is an isomorphism.
- For `ψ ≠ 1` and perverse `K` the transform `K'` is perverse (Laumon (1.3.2.3)), and
  the concentration of `RΦ_{η̄'}(K')` follows from the exact sequence above. The
  concentration of the stalk of `RΦ(B^nr)` then follows from clause 3. For `ψ = 1` the
  kernel is `pr^*` of the zero extension of `K` to `D`. It is then locally acyclic
  relative to `S^nr` by SGA 4½ *Th. finitude* (2.16), so `RΦ(B^nr)` is zero. By clause 3,
  `RΦ_{η̄'}(K')` is zero too.
- Clauses 2, 4 and 5 and the systems `S` and `T` come from the canonical vanishing
  cycles functor of SGA 7 XIII, with its action of `G_{η'}` and its proper exchange.
  The canonical constructions are natural in `K`, and the trait restriction, the
  proper exchange and the restriction to a rational point commute with the Galois
  action. Every chosen cone is isomorphic to the canonical vanishing cycles by an
  isomorphism of triangles whose first two components are identities. Transporting the
  canonical maps along these isomorphisms gives `S`, `T` and `t` on the chosen cones
  satisfying all the clauses.

`FourierFiniteCycleRankStatement` quantifies over `k`, `ℓ` and a character `ψ ≠ 1`, a
complex `K` with perverse Weil realization, a finite field `κ` over `k` with
`ringChar κ ≠ ℓ`, `a ∈ κ`, and the closed point `z` of `A'` under `a`, that is,
`z.1 = fourierBaseChangePoint k κ a` with `z : (fourierLine k).left.finitePoints`. Let
`r` be `Module.finrank` over `Γ(Λ)` (`MonObj.Γ`) of `R⁻¹Φ_{η̄'}(K')`, the degree `−1`
cohomology of the stalk at `s̄`. The statement asserts:

0. `R⁻¹Φ_{η̄'}(K')` and the degree `−1` cohomology of the stalk of `RΦ(B^nr)` at
   `(∞, s̄)` are finite modules over `Γ(Λ)` (`Module.Finite`). The constant sections
   `Profinite.PadicAlgCl.constRingHom` identify `Γ(Λ)` with the field `ℚ̄_ℓ`, so this
   says they are finite-dimensional, and `r` and the `Module.finrank` of item 1 are
   their actual dimensions. `Module.finrank` alone is `0` on infinite-dimensional spaces, so
   without item 0 the equalities below would not distinguish such a space from zero.
   Laumon's exact sequence of (2.3.2) consists of finite-dimensional stalks, and
   Corollaire (2.3.2.3) computes a finite rank.
1. The degree `−1` cohomology of the stalk of `RΦ(B^nr)` at `(∞, s̄)` has dimension `r`.
   This is the rank form of (2.3.2.1)(iii).
2. `r = stalkRank K' z − genericRank K'`. These are the signed ranks of `EulerPoincare`,
   `Σ_i (−1)^i dim 𝓗^i` at `z̄` and at the generic point. For perverse `K'` the generic
   rank is `−dim F'_{η̄'}` and the stalk rank at `z` is
   `dim 𝓗⁰(K'_{s̄'}) − dim 𝓗⁻¹(K'_{s̄'})`, so this is the exact sequence of (2.3.2).
3. For `a ≠ 0`: `r = −infinitySlopeRank k ℓ K {1} + slopeOneTwistedSwan κ ℓ K_κ (ψ ∘ Tr) a`,
   where `K_κ = fourierBaseChange k ℓ κ K` and `ψ ∘ Tr = traceCharacter k ψ κ`.
4. For `a = 0`: `r = −infinitySlopeRank k ℓ K [0, 1) + infinitySlopeSwan k ℓ K [0, 1)`.

The invariants of `FourierRanks` are signed. For a shifted perverse sheaf `K` with
`𝓗⁻¹K = F`, `infinitySlopeRank K I = −r((F_{η̄∞})_I)` and
`infinitySlopeSwan K I = −s((F_{η̄∞})_I)`. Likewise
`slopeOneTwistedSwan κ ℓ K_κ (ψ ∘ Tr) a = −s((F_{η̄∞})_1 ⊗ 𝓛_ψ(a x)_{η̄∞})`. So items 3
and 4 are Laumon's (2.3.2.3)(i) and (ii). In (i) Laumon's twist `𝓛(x·s')` is the
twist by `ψ ∘ Tr_{κ/k}(a x)` over `κ`. The Swan conductor does not change under the
unramified base change from `k` to `κ` at `∞`. The hypothesis `ψ ≠ 1` makes `K'`
perverse, which item 2 needs.

## Correspondence with the row

| Row item | Declaration |
| --- | --- |
| use the trait restriction of the transform at the finite target point before proper exchange on that strict chart | `finiteFourierTargetComparison`, built from `finiteFourierTraitRestrictionMap`; `finiteFourierStalkRestriction` applies `Φ` to it and then the proper exchange `t` (`IsFiniteFourierExchangeThird`) |
| finite-chart acyclicity reduces `RΦ` of the transform to the source point at infinity | clauses 1 and 3 of `IsFiniteFourierStalkComparison`: `RΦ(B^nr)` vanishes on `A × s̄`, and the restriction `RΦ_{η̄'}(K') ⟶ RΦ(B^nr)_{(∞, s̄)}` is an isomorphism |
| the restriction isomorphisms and their Galois compatibility (prose under the table) | clauses 3–5: isomorphism, `rationalPointStalkAction` compatibility, naturality in `K` |
| concentration in degree `−1`, `K` perverse, kernel shift `[1]` | the first part of `FourierFiniteVanishingCyclesStatement` |
| finite dimension = signed stalk rank − signed generic rank | items 0, 1 and 2 of `FourierFiniteCycleRankStatement` |
| `r(V_1) − s(V_1 ⊗ Lψ(ax))` at `a ≠ 0`, `r(V_{<1}) − s(V_{<1})` at `0'` | items 3 and 4 of `FourierFiniteCycleRankStatement` |

The row's statement `FourierFiniteVanishingCyclesStatement` is split into the
statement itself and the two predicates `IsFiniteFourierExchangeThird` and
`IsFiniteFourierStalkComparison`, which hold the conditions at one input. The
remaining definitions are the points, chart maps, comparison maps and the restriction
that the statements need and that the Library does not otherwise contain.

## External declarations

The module uses the following declarations of the Library.

- `Traits`: `endRing`, `endField`, `endGenericClosure`, `endResidue`,
  `endStrictRing`, `endStrictRingHom`, `endStrictTrait`, `endUnramifiedField` and
  `laurentSeriesRatFuncAlgebra`. `StrictTargetTrait`: `strictResidueRing`,
  `strictResidueBaseHom` and `strictMaximalIdeal`.
- `NearbyCycles`: `strictChart`, `strictChartStructure`, `strictChartProjection`,
  `strictChartPullback`, `strictChartSpecial`, `strictTraitSpecialPoint`,
  `traitNearbyModel` and `rationalStrictChartPoint`. `IsolatedNearbyCycles`:
  `strictChartMap`, `strictChartMap_structure`, `strictChartSpecialMap` and
  `traitNearbyModelMap`.
- `VanishingCycles`: `chartVanishingTriangle`, `chartVanishingCycles`,
  `vanishingCycles`, `VanishingCyclesMaps` with `VanishingCyclesMaps.map`,
  `VanishingCyclesMaps.act` and `VanishingCyclesMaps.IsSystem`, and
  `IsVanishingCyclesProperExchange`. `NearbyCycleContinuity`: `pointStalkComplex`,
  `pointStalkCohomology` and `rationalPointStalkAction`.
- `FourierRealization`: `fourierLine`, `fourierPlane`, `fourierSecondProjection`,
  `fourierProjectionCompactification`, `fourierKernelZeroExtension`,
  `boundedConstructibleArithmeticFourier`, `weilRealization` and the instances
  `instIsSeparatedHomSchemeFourierLine`, `instLocallyOfFiniteTypeHomSchemeFourierLine`
  and `instQuasiCompactHomSchemeFourierLine`. `FourierTraitRestriction`:
  `finiteFourierProjection`, `finiteFourierTargetTrait`, `finiteFourierShiftedKernel`,
  `fourierTraitProjection`, `fourierStrictSourceMap`, `fourierStrictTargetMap`,
  `fourierStrictProjection` and `finiteFourierTraitRestrictionMap`. `KernelAcyclicity`:
  `fourierChartSpecial`, `finiteFourierChartKernel`, `finiteFourierChartVanishingCycles`
  and `finiteFourierAffineSpecialOpen`.
- `EulerPoincare`: `stalkRank` and `genericRank`. `FourierRanks`: `infinitySlopeRank`,
  `infinitySlopeSwan`, `slopeOneTwistedSwan`, `traceCharacter`, `fourierBaseChange`,
  `fourierBaseChangePoint` and `fourierLine_isIntegral`.

Elaboration also uses auxiliary proofs that Lean generated for some of these Library
declarations.

The following weil-conjectures declarations are used directly in this module. Each
reports exactly `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`,
except `CategoryTheory.MonObj.Γ`, which depends on no axioms. The two statements and
every definition and theorem written in the module report exactly these three axioms,
and no auxiliary declaration that Lean generates for the module depends on any other
axiom.

- Geometry: `AlgebraicGeometry.affineLine`, `AlgebraicGeometry.ProjectiveLine.infinity`
  and `AlgebraicGeometry.ProjectiveLine.infinity_over` give the point at infinity of the
  relative projective line. `AlgebraicGeometry.Compactification.Z` is the compactified
  space `D × A'`. `AlgebraicGeometry.Compactification.overObj` is used by
  `finiteFourierShiftedKernelMap` and its auxiliary proofs, whose complexes live on `D × A'`. `AlgebraicGeometry.Scheme.finitePoints` gives the
  closed points `z`.
- Perversity: `AlgebraicGeometry.WeilComplex`, `AlgebraicGeometry.instCategoryWeilComplex`
  and `AlgebraicGeometry.WeilComplex.IsCurvePerverse`.
- Nearby cycles: `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom`,
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom.total`,
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom.commSq_i` (the
  special-fibre square passed to `IsVanishingCyclesProperExchange`),
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.total` and
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.i`.
- Derived functors and adjunctions:
  `AlgebraicGeometry.ProEtale.CondensedRing.upperStar` (the notation `(f)^*⟦Λ⟧`),
  `AlgebraicGeometry.ProEtale.CondensedRing.upperStar_additive`,
  `AlgebraicGeometry.ProEtale.CondensedRing.preservesKFlatQuasiIso_upperStar`,
  `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar` (the notation `(f)_*⟦Λ⟧`),
  `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar_additive`,
  `AlgebraicGeometry.ProEtale.CondensedRing.commShift_rightDerivedLowerStar` (the shift
  compatibility of `Rc_{s*}` used by the triangle in `IsFiniteFourierExchangeThird`),
  `AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction`,
  `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp`,
  `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq`,
  `AlgebraicGeometry.ProEtale.CondensedRing.rightDerivedLowerStarComp`,
  `CategoryTheory.Functor.leftDerivedFunctor` (the notation `L(F)`),
  `CategoryTheory.Functor.rightDerivedFunctor` (the notation `R(F)`),
  `CategoryTheory.Functor.PreservesKFlatQuasiIso`,
  `CategoryTheory.Abelian.HasFunctorialFlatResolution`,
  `CategoryTheory.Abelian.HasKInjectiveResolutions`,
  `CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian` and
  `HasDerivedCategory.ofIsGrothendieckAbelian`.
- Stalk coefficient complexes, used by `pointComplexMap`:
  `AlgebraicGeometry.ProEtale.specZ`, `AlgebraicGeometry.ProEtale.toSpecZ`,
  `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingCoefficientSections`,
  `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections`,
  `CategoryTheory.Mod.regularEndRingHom`, `ModuleCat.isGrothendieckAbelian_of_commRing`
  and `CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall`.
- Ranks: `CategoryTheory.MonObj.Γ`, the ring `Γ(Λ)` of global sections of the
  coefficient ring object, with its instances `CategoryTheory.MonObj.Γ.instRing` and
  `CategoryTheory.MonObj.Γ.instCommRing`.
- Adic coefficients: `Profinite.padicAlgClRingObj`,
  `Profinite.padicAlgClCondensedRing`, `Profinite.isCommMonObj_padicAlgClRingObj`,
  `AlgebraicGeometry.ProEtale.condensedRingObj`,
  `AlgebraicGeometry.ProEtale.isCommMonObj_condensedRingObj`,
  `AlgebraicGeometry.ProEtale.BoundedConstructible` and
  `AlgebraicGeometry.ProEtale.boundedConstructible`.
- Instances found by elaboration for the monoidal, abelian and sheaf structures of
  the coefficient categories:
  `AddCommGrpCat.hasFunctorialFlatResolution`, `AddCommGrpCat.monoidalCategory`,
  `AddCommGrpCat.monoidalClosed`, `AddCommGrpCat.monoidalPreadditive`,
  `AddCommGrpCat.symmetricCategory`,
  `CategoryTheory.BraidedCategory.preservesColimitsOfShape_flip_curriedTensor_obj`,
  `CategoryTheory.Mod.braidedCategory`, `CategoryTheory.Mod.hasExactColimitsOfShape_int`,
  `CategoryTheory.Mod.hasFunctorialFlatResolution`, `CategoryTheory.Mod.instAbelian`,
  `CategoryTheory.Mod.instPreadditive`, `CategoryTheory.Mod.monoidalCategory`,
  `CategoryTheory.Mod.monoidalClosed`,
  `CategoryTheory.Mod.instMonoidalPreadditive_weilConjectures`,
  `CategoryTheory.Mod.instIsGrothendieckAbelian_weilConjectures`,
  `CategoryTheory.Mod.instHasColimitsOfShapeOfPreservesColimitsOfShapeTensorLeft_weilConjectures`,
  `CategoryTheory.Sheaf.monObj_sheafCompose_obj`,
  `CategoryTheory.Sheaf.monoidalPreadditive`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall`,
  `CategoryTheory.GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall`,
  `CategoryTheory.GrothendieckTopology.hasSheafify_proEtTopology`,
  `CategoryTheory.GrothendieckTopology.isGrothendieckAbelian_sheaf_proEtTopology`,
  `CategoryTheory.InternalAbelianSheafModule.comparison_essentiallySmall`,
  `AlgebraicGeometry.ProEtale.hasFunctorialFlatResolution_sheaf`,
  `AlgebraicGeometry.ProEtale.sheafMonoidalCategory`,
  `AlgebraicGeometry.ProEtale.sheafBraidedCategory`,
  `AlgebraicGeometry.ProEtale.sheafSymmetricCategory`,
  `AlgebraicGeometry.ProEtale.sheafMonoidalClosed`,
  `AlgebraicGeometry.ProEtale.preservesColimitsOfSize_tensorLeft_sheaf`,
  `AlgebraicGeometry.ProEtale.preservesColimitsOfSize_tensorRight_sheaf`,
  `AlgebraicGeometry.ProEtale.preservesFiniteColimits_tensorLeft_sheaf`,
  `AlgebraicGeometry.ProEtale.upperStarFromPoint`,
  `AlgebraicGeometry.ProEtale.laxBraided_upperStarFromPoint`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules_grothendieck`,
  `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid`,
  `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory`,
  `AlgebraicGeometry.ProEtale.QuotientChange.Modules`,
  `SheafOfModules.RingedCoefficientProjection.cachedSheafifyModules` and
  `SheafOfModules.RingedCoefficientProjection.cachedWeakSheafifyModules`.
- Local instances `finiteProperCache9` and `finiteProperCache11` of the module
  `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteProperBaseChange`,
  declared there with `local instance` and recorded under these names. They are the
  monoidal structures given by Mathlib's `CategoryTheory.Sheaf.monoidalCategory` on abelian
  sheaves on the pro-étale site of a scheme and on condensed abelian groups. Elaboration uses them in auxiliary proofs of
  `finiteFourierTargetComplex`, `finiteFourierChartKernelMap`,
  `finiteFourierTargetComparison`, `finiteFourierStalkRestriction` and
  `IsFiniteFourierStalkComparison`.
- Private instances found by elaboration, grouped by defining module. Lean
  records each one under the name `_private.<module>.0.<name>`.
  - `WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage`:
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedExactSequential`,
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedModulePreadditive`,
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorLeftSequential` and
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorRightSequential`.
  - `WeilConjectures.AlgebraicGeometry.ProperBaseChange.CechPerfectModelCompleteness`:
    `AlgebraicGeometry.Scheme.proEtaleSiteSmall`.
  - `WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence`:
    `AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_four`,
    `AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_left` and
    `AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_right`.
  - `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools`:
    `AlgebraicGeometry.ProEtale.CondensedRing.modulesFlat`.
  - `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteModelStratumFiltration`:
    `essentiallySmallSelfInstance`.
  - `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar`:
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedCoequalizers`.
- Auxiliary proofs that Lean generated in weil-conjectures modules, listed by
  parent declaration and suffix:
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_1`,
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_2`,
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_3`,
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_5`,
  `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_2`,
  `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_3`,
  `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_6`,
  `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_9`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_1`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_2`,
  `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_1`,
  `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_2`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_1`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_2`,
  `Profinite.padicIntegersRingObj._proof_1`,
  `Profinite.padicIntegersRingObj._proof_2` and
  `AlgebraicGeometry.ProEtale.pointLowerStar._proof_1`.
  The parents `Profinite.padicIntegersRingObj` and
  `AlgebraicGeometry.ProEtale.pointLowerStar` are not themselves used directly.

As in `NearbyCycles`, the module switches off the weil-conjectures instances
`CategoryTheory.sfbRegularAbMonoidal` and `CategoryTheory.sfbRegularAbSymmetric`.
For that monoidal structure on abelian sheaves `Profinite.padicAlgClRingObj ℓ` is not
a ring object. As in `FourierRealization`, it also switches off
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, whose morphisms lie in
another universe. No term of the module uses these three instances. As in
`NearbyCycles`, the derived categories are those of the local instance
`HasDerivedCategory.ofIsGrothendieckAbelian`, installed with priority 20000 by the
`attribute [local instance 20000]` line.
