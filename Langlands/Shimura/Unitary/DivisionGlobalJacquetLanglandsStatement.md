# The global Jacquet–Langlands transfer for the unit group of a division algebra

This module states the global Jacquet–Langlands correspondence of Badulescu
2008, Theorem 5.1(a), for the unit group `A^×` of a central division algebra
`A` over a totally complex number field (the case `n = 1` of the theorem). It is
put in the form used by the Library's canonical `L²`, and records only what
strong multiplicity one for `A^×` needs. The module contains no proof.

It declares

- `Langlands.Shimura.HarrisClozel.divisionSplitChart`, a group isomorphism
  from the local points of the unit group scheme of `A` at a split finite place
  onto the local points of `GL_{r+1}`, attached to a split chart of the
  completion of `A`;
- `Langlands.Shimura.HarrisClozel.IsSplitConstituentTransfer`, the relation
  between a representation of `A^×(𝔸_F)` and one of `GL_{r+1}(𝔸_F)` saying
  that, at almost all finite places, every finite constituent of the first is
  a finite constituent of the second pulled back along every split chart;
- the proposition
  `Langlands.Shimura.HarrisClozel.DivisionGlobalJacquetLanglandsStatement`.

## Definitions

Throughout, `F : Type` is a number field and `A : Type` a finite-dimensional
`F`-algebra; `divisionGroup (E := F) (A := A)` is the unit group scheme
`FiniteAlgebraUnits.groupScheme (Module.finBasis F A)` of `A` (module
`Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement`), and
`GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)` is the
group scheme `GL_{r+1}` over `F` (module `Langlands.GroupScheme.GeneralLinear`).
For a finite place `p`, `CompletedAlgebra F A p = F_p ⊗[F] A` is the completion
of `A` at `p` (module `Langlands.Shimura.Unitary.FiniteScalarExtension`).

**`divisionSplitChart p s`.** For a finite place `p` and an
`F_p`-algebra isomorphism `s : F_p ⊗[F] A ≃ₐ M_{r+1}(F_p)` (a split chart), it is
the group isomorphism

```
PlaceGroupPoints F (divisionGroup) (.inr p)  ≃*
  PlaceGroupPoints F (GL_{r+1}) (.inr p)
```

obtained by composing the split chart
`FiniteAlgebraUnits.PlaceChart.matrixMulEquiv A p r s` onto `GL_{r+1}(F_p)`
(module `Langlands.GroupScheme.FiniteAlgebraSplitLocalChart`; it identifies the
local points with `(F_p ⊗[F] A)^×` and applies `s` on units) with the inverse of
the coordinate isomorphism
`GroupScheme.GeneralLinear.affinePointsEquiv (Fin (r + 1)) (CommRingCat.of F)
(placeCompletion F (.inr p))` from the local points of `GL_{r+1}` onto the
invertible matrices over `F_p`. Concretely, it sends a unit `x` of `F_p ⊗[F] A`
to the point of `GL_{r+1}` with matrix `s x`.

**`IsSplitConstituentTransfer ρ ρ'`.** For representations `ρ` of
`AdelicGroupPoints F (divisionGroup)` on `V` and `ρ'` of
`AdelicGroupPoints F (GL_{r+1})` on `V'` (complex vector spaces in `Type 0`), it
says: there is a finite set `bad` of finite places such that at every finite
place `p ∉ bad`

- there is a split chart `F_p ⊗[F] A ≃ₐ M_{r+1}(F_p)`, and
- for every split chart `s`, every `X : ModuleCat.{0} ℂ` and every
  representation `τ` of `PlaceGroupPoints F (divisionGroup) (.inr p)` on `X`
  with `IsFiniteConstituent ρ p X τ`, there are `Y : ModuleCat.{0} ℂ` and a
  representation `σ` of `PlaceGroupPoints F (GL_{r+1}) (.inr p)` on `Y` with
  `IsFiniteConstituent ρ' p Y σ` and a `Representation.Equiv` from
  `σ.comp (divisionSplitChart p s).toMonoidHom` to `τ`.

`IsFiniteConstituent` (module
`Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement`) asks that
the local representation be irreducible and admissible and that it embed
equivariantly into the restriction of the global representation along
`AdelicGroupPoints.ofPlace`.

## Statement

`DivisionGlobalJacquetLanglandsStatement` says: let

- `F : Type` be a totally complex number field (`IsTotallyComplex F`);
- `A : Type` be a nonzero (`Nontrivial A`) finite-dimensional central
  `F`-algebra (`Algebra.IsCentral F A`) in which every nonzero element is a
  unit, so a central division algebra over `F`, with
  `Module.finrank F A = (r + 1)²`;
- `G := divisionGroup (E := F) (A := A)` and
  `H := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)`;
- `hCST : CentralSplitTorusCharacterStatement.{0}`,
  `hG : IsConnectedReductive G` and `hH : IsConnectedReductive H` be the
  hypotheses on which the canonical quotient `L²` spaces are built (module
  `Langlands.Global.AdelicRestrictionSplitCentreCanonical`).

Then there is a map `𝒢` from the subrepresentations of
`canonicalL2RightAction F G hCST hG` (the right regular representation of
`G(𝔸_F)` on `L²(A_G G(F) \ G(𝔸_F))`) to the subrepresentations of
`canonicalL2RightAction F H hCST hH` such that

1. for every subrepresentation `T` with `IsClosedIrreducible T`, the
   subrepresentation `𝒢 T` is closed irreducible and
   `IsSplitConstituentTransfer T.toRepresentation (𝒢 T).toRepresentation`
   holds;
2. for closed irreducible `T` and `T'`, if some `Representation.Equiv` from
   `(𝒢 T).toRepresentation` to `(𝒢 T').toRepresentation` is an isometry, then
   some `Representation.Equiv` from `T.toRepresentation` to
   `T'.toRepresentation` is an isometry.

`IsClosedIrreducible` (module
`Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement`) means nonzero,
closed, and with no proper nonzero closed invariant subspace.

The module declares two private local instances, that the scheme of
`GL_{r+1}` over `F` is affine (`isAffine_groupScheme`) and locally of finite
type over `F` (from the smoothness in `isConnectedReductive_generalLinear`,
module `Langlands.GroupScheme.Reductive.GeneralLinear`). They are needed to
elaborate `IsFiniteConstituent` and the canonical `L²` for `GL_{r+1}`, and they
are not visible outside the module.

## Source

- A. I. Badulescu, *Global Jacquet–Langlands correspondence, multiplicity one
  and classification of automorphic representations*, Invent. Math. 172
  (2008), 383–438 (`badulescu-2008-global-jl`).
  - §4, printed pp. 408–409 (LaTeX source `0704.2920.tex`, lines 1636–1720):
    `F` is a global field of characteristic zero, `D` a central division
    algebra over `F` of dimension `d²`, `A = M_n(D)`. For every place `v` an
    isomorphism `A_v ≃ M_{r_v}(D_v)` is fixed once and for all; `A` is split
    at `v` if `d_v = 1`, and the set `V` of places where `A` is not split is
    finite and assumed to contain no infinite place. Discrete series of
    `G'(𝔸) = GL_n(D)(𝔸)` are the irreducible subrepresentations of the
    representations `R'_ω` on `L²(Z(𝔸) G'(F) \ G'(𝔸); ω)`; each is a restricted
    Hilbert tensor product of its local components `π_v`. `DS'_n` is the set of
    discrete series of `G'_n(𝔸)` (§4.2, line 1735), and `DS_n` that of
    `G_n(𝔸) = GL_n(𝔸)` (§4.3).
  - Theorem 5.1(a), printed p. 413 (lines 1960–1966): there is a unique map
    `𝐆 : DS'_n → DS_{nd}` such that, for `π = 𝐆(π')`, `|LJ|_v(π_v) = π'_v` at
    every `v ∈ V` and `π_v = π'_v` at every `v ∉ V`; the map is injective, and
    its image is the set of `D`-compatible discrete series.
  - Proof for `n = 1`, printed pp. 417–418: the injectivity of `𝐆`, and the
    remark that strong multiplicity one for `G_d` together with
    `σ'_v = 𝐆(σ')_v` for all `v ∉ V` gives Theorem 5.1(c) for `G'_1`.

## Derivation from the source

The proposition is Badulescu's Theorem 5.1(a) with `n = 1`, `D = A` and
`d = r + 1`, read through the following identifications. Steps 2, 3 and 5 of the
Markdown page of `DivisionStrongMultiplicityOneStatement` (module
`Langlands.Shimura.Unitary.DivisionStrongMultiplicityOneStatement`) are used
for `A^×` and, verbatim, for `GL_{r+1}`.

1. **The source's hypotheses hold.** A number field has characteristic zero,
   and since every infinite place of `F` is complex, `A` is split at every
   infinite place; so `V` consists of finitely many finite places.
2. **Closed irreducible summands are discrete series.** A closed irreducible
   summand `T` of `L²([G])` is, up to a fixed positive multiple of the norm, a
   discrete series `π'_T ∈ DS'_1` with central character trivial on `A_G`
   (step 2 of the page cited above). Conversely, for `H = GL_{r+1}`, a
   discrete series of `GL_{r+1}(𝔸)` whose central character is trivial on
   `A_H` is realized, by the same identification, as a closed irreducible
   summand of `L²([H])`: the identification multiplies norms by a fixed
   positive constant, so it carries closed subspaces to closed subspaces.
3. **Definition of `𝒢`.** For a closed irreducible `T`, let
   `π = 𝐆(π'_T) ∈ DS_{r+1}`. At every place `v ∉ V` the fixed isomorphism
   `ι_v : A_v ≃ M_{r+1}(F_v)` is `F_v`-linear, so it restricts to the identity
   on the centres `F_v^×`, and `π_v ≅ π'_{T,v}` gives equal central characters
   at `v`. Two continuous characters of `𝔸_F^× / F^×` that agree at all places
   outside a finite set `S` are equal: their quotient is trivial on `F^×` and
   on the ideles that are `1` at `S`, and `F^×` is dense in `∏_{v ∈ S} F_v^×`
   (weak approximation). So `π` and `π'_T` have the same central character,
   trivial on `A_H = A_G` (both are the positive real scalars, embedded
   diagonally at the infinite places). By step 2, `π` is realized by a closed
   irreducible summand of `L²([H])`; let `𝒢 T` be one of them. On the other
   subrepresentations `𝒢` takes an arbitrary value, for instance `⊥`.
4. **Transfer at split places.** Let `bad` be the set of finite places in `V`.
   For a finite place `p ∉ bad` a split chart exists (for instance `ι_p`). Let
   `s` be any split chart. By the Skolem–Noether theorem the automorphism
   `s ∘ ι_p⁻¹` of `M_{r+1}(F_p)` is conjugation by some `h ∈ GL_{r+1}(F_p)`. A
   finite constituent `τ` of `T` at `p` is isomorphic to the smooth part
   `π'^∞_{T,p}` of the local component (step 3 of the page cited above), and
   the smooth part `σ = π_p^∞` of the local component of `𝒢 T` is a finite
   constituent of `𝒢 T` at `p`. Since `π_p ≅ π'_{T,p}` through `ι_p`, the
   pullback of `σ` along `ι_p` is isomorphic to `τ`; the pullback along `s`
   differs from it by conjugation by `h`, and `σ(h)` is an isomorphism between
   `σ ∘ Ad(h)` and `σ`. Hence `σ.comp (divisionSplitChart p s)` is isomorphic
   to `τ`, which is `IsSplitConstituentTransfer` for `T` and `𝒢 T`.
5. **Injectivity.** If `𝒢 T` and `𝒢 T'` are isometrically equivalent, then
   `𝐆(π'_T) = 𝐆(π'_{T'})`, so `π'_T = π'_{T'}` by the injectivity of `𝐆`, and
   `T`, `T'` are isomorphic representations of `G(𝔸_F)`. As in step 5 of the
   page cited above, an isomorphism of irreducible unitary representations can
   be rescaled to a linear isometric equivalence.

## Choices in the formulation

- `𝒢` is a map of subrepresentations, not of isomorphism classes of discrete
  series: the Library has no type of such classes, and the map is obtained from
  Badulescu's `𝐆` by choosing a realization (step 3). Its values on
  subrepresentations that are not closed irreducible play no role.
- Only the properties used to deduce strong multiplicity one for `A^×` are
  stated: the agreement of local components at almost all split finite places,
  and injectivity. The proposition omits the conditions at the places of `V`
  (the local correspondence `|LJ|_v`) and at the infinite places, the
  uniqueness of `𝐆` and the description of its image.
- The local agreement is required for every split chart, while the source fixes
  one identification `ι_p`. By step 4 the two forms are equivalent, and the
  form for every chart does not need a choice of `ι_p`.
- Of the agreement of local components only one direction is stated: every
  finite constituent of `T` comes from one of `𝒢 T`. (The converse also holds,
  by the same argument.)
- Injectivity is stated for isometric equivalences, the form in which
  `DivisionStrongMultiplicityOneStatement` and
  `GeneralLinearDiscreteStrongMultiplicityOneStatement` (module
  `Langlands.Shimura.Unitary.GeneralLinearDiscreteStrongMultiplicityOneStatement`)
  state their conclusions.
- The dimension `(r + 1)²` is a hypothesis that names the rank of the matrix
  group. Every central division algebra of finite dimension has square
  dimension, so the hypothesis only fixes `r`.
- The algebra is assumed nontrivial and the field totally complex, as in
  `DivisionStrongMultiplicityOneStatement`.

## Boundary

This module states the proposition and does not prove it. It does not state
Badulescu's Theorem 5.1(b)–(d), the local correspondence at the places of `V`,
or the factorization of discrete series into local components; these appear
only in the derivation above.
