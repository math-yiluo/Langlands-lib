# Strong multiplicity one for the unit group of a division algebra

This module states one proposition,
`Langlands.Shimura.HarrisClozel.DivisionStrongMultiplicityOneStatement`. It is
the strong multiplicity one theorem of Badulescu 2008, Theorem 5.1(c), for the
unit group of a central division algebra over a totally complex number field.
It is put in the form used by the Library's canonical `L²` of the division
group: two closed irreducible summands whose finite local constituents agree
at almost all finite places are isometrically equivalent. The module contains
no proof.

## Statement

Let

- `F : Type` be a totally complex number field (`IsTotallyComplex F`);
- `A : Type` be a nonzero (`Nontrivial A`) finite-dimensional central
  `F`-algebra (`Algebra.IsCentral F A`) in which every nonzero element is a
  unit. A nontrivial ring whose nonzero elements are units is a division ring,
  so `A` is a central division algebra over `F` of positive dimension. (The
  hypothesis `Nontrivial A` is needed: the zero algebra also satisfies the
  other algebra hypotheses, vacuously or because centrality is only an
  inclusion of the centre in the scalars, and it lies outside the source's
  setting.)
- `G := divisionGroup (E := F) (A := A)` be its unit group scheme, the
  `FiniteAlgebraUnits.groupScheme` of `A` over `F` (module
  `Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement`);
- `hCST : CentralSplitTorusCharacterStatement.{0}` and
  `hG : IsConnectedReductive G` be the two hypotheses on which the canonical
  quotient `L²` is built (module
  `Langlands.Global.AdelicRestrictionSplitCentreCanonical`);
- `T` and `T'` be subrepresentations of `canonicalL2RightAction F G hCST hG`,
  the right regular representation of `G(𝔸_F)` on
  `L²([G]) = L²(A_G G(F) \ G(𝔸_F))` for `canonicalMeasure F G`, with
  `IsClosedIrreducible T` and `IsClosedIrreducible T'` (nonzero, closed, and
  with no proper nonzero closed invariant subspace).

Suppose there is a finite set `bad` of finite places of `F` such that at every
finite place `p ∉ bad` there are representations `τ` and `τ'` of
`PlaceGroupPoints F G (.inr p) = G(F_p)` with

- `IsFiniteConstituent T.toRepresentation p X τ`,
- `IsFiniteConstituent T'.toRepresentation p X' τ'`, and
- `τ ≃ τ'` (a `Representation.Equiv`).

`IsFiniteConstituent` (module
`Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement`) asks that
the local representation be irreducible and admissible (in particular smooth)
and that it embed equivariantly into the restriction of the global
representation along `AdelicGroupPoints.ofPlace`.

Then there is a `Representation.Equiv` from `T.toRepresentation` to
`T'.toRepresentation`, that is a `ℂ`-linear equivalence intertwining the
actions of `G(𝔸_F)`, which is an isometry for the `L²` norm.

All fields, algebras and local carriers are in `Type 0`
(`ModuleCat.{0} ℂ`), as in the statements of the module
`Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement`.

## Source

- A. I. Badulescu, *Global Jacquet–Langlands correspondence, multiplicity one
  and classification of automorphic representations*, Invent. Math. 172
  (2008), 383–438 (`badulescu-2008-global-jl`).
  - §4, "Basic facts and notations (global)", printed pp. 408–409 (LaTeX source
    `0704.2920.tex`, lines 1636–1720): `F` is a global field of characteristic
    zero, `D` a central division algebra over `F`, `A = M_n(D)` split at every
    infinite place, `G' = A^×`. For a unitary smooth character `ω` of the
    centre `Z(𝔸)` trivial on `Z(F)`, `R'_ω` is the right regular
    representation on the space `L²(Z(𝔸) G'(F) \ G'(𝔸); ω)` of functions `f`
    on `G'(𝔸)` that are left `G'(F)`-invariant, satisfy `f(zg) = ω(z) f(g)`
    for `z ∈ Z(𝔸)`, and have `|f|²` integrable over
    `Z(𝔸) G'(F) \ G'(𝔸)`; a *discrete series* of `G'(𝔸)` is an irreducible
    subrepresentation of some `R'_ω`. Every discrete series is isomorphic to a
    restricted Hilbert tensor product of "(smooth) irreducible unitary
    representations" `π_v` of the local groups as in Flath, its *local
    components*, each determined up to isomorphism.
  - Theorem 5.1(c), printed p. 413 (LaTeX source lines 1973–1975): if `π'`
    and `π''` are discrete series of `G'_n(𝔸)` with `π'_v ≅ π''_v` for almost
    all places `v`, then `π'_v ≅ π''_v` for all `v`.
- D. Flath, *Decomposition of representations into tensor products*, in
  *Automorphic Forms, Representations and L-Functions*, Proc. Sympos. Pure
  Math. 33, part 1 (1979), 179–183 (`flath-1979-tensor-products`),
  Theorem 4, printed p. 182. Part (1): a continuous irreducible unitary
  representation `π` of `G(𝔸)` is isomorphic to a restricted Hilbert tensor
  product `⊗ π_v` of continuous irreducible unitary representations of the
  local groups `G(F_v)`, almost all unramified, with factors unique up to
  isomorphism. Part (3): the `K`-finite vectors of `π` form an irreducible
  admissible `G(𝔸)`-module whose factor at `v` is the space of `K_v`-finite
  vectors of `π_v`. By the convention on the same page, at an infinite place
  this factor is an admissible `(g_v, K_v)`-module. At a finite place `v`,
  which is the only case used below, the `K_v`-finite vectors of `π_v` are its
  smooth vectors (a finite-dimensional continuous representation of the
  profinite group `K_v` factors through a finite quotient), and they form an
  irreducible admissible smooth representation of `G(F_v)`.

## Derivation from the source

The proposition is Badulescu's Theorem 5.1(c) with `n = 1` and `D = A`, read
through the following identifications.

1. **The source's hypotheses hold.** A number field has characteristic zero.
   Every infinite place of a totally complex field is complex, and
   `A ⊗_F ℂ` is a matrix algebra because the Brauer group of `ℂ` is trivial,
   so `A` is split at every infinite place.
2. **`T` is a discrete series.** In `[G] = A_G G(F) \ G(𝔸_F)` the group `A_G`
   is, for `G = A^×`, the group of positive real scalars embedded diagonally
   at the infinite places, and `Z(𝔸) / A_G Z(F) = 𝔸_F^× / ℝ_{>0} F^×` is
   compact. The centre `Z(𝔸)` acts on `L²([G])` by unitary operators commuting
   with `G(𝔸_F)`, so by Schur's lemma it acts on the irreducible unitary
   representation `T` by a unitary character `ω`, trivial on `Z(F)` and on
   `A_G`. Read for `L²` classes, this means: for every `z ∈ Z(𝔸)`, each `f`
   in `T` satisfies `f(zg) = ω(z) f(g)` for almost every `g`, which is
   Badulescu's equivariance condition up to null sets. For such `f` the
   function `|f|²` is invariant under `Z(𝔸)`, and the fibres of
   `A_G G(F) \ G(𝔸) → Z(𝔸) G(F) \ G(𝔸)` are copies of the compact group
   `Z(𝔸) / A_G Z(F)`. Integrating `|f|²` over the fibres shows that the
   squared `L²([G])` norm of `f` is a fixed positive constant `c` times its
   squared norm in `L²(Z(𝔸) G(F) \ G(𝔸); ω)`: with compatible Haar
   normalizations `c` is the volume of `Z(𝔸) / A_G Z(F)`, and with
   independently fixed normalizations `c` is still a fixed positive
   constant. So the two norms differ by the factor `√c`, and the
   identification carries `T` to a closed irreducible subrepresentation of
   `R'_ω`, a discrete series in Badulescu's sense; likewise `T'`. Being an
   isomorphism of representations and a constant multiple of an isometry, it
   preserves the unitary structure up to that constant.
3. **Finite constituents are the local components.** Let `p` be a finite
   place. Write `T ≅ π_p ⊗̂ H'` with `H'` the Hilbert tensor product of the
   components away from `p` (Flath, Theorem 4(1)). For an open compact subgroup `K` of `G(F_p)`
   the `K`-fixed vectors are `π_p^K ⊗ H'`, where `π_p^K` is finite-dimensional
   because irreducible unitary representations of `G(F_p)` are admissible.
   Hence the smooth vectors of `T` for `G(F_p)` form `π_p^∞ ⊗ H'`, a direct sum
   of copies of the irreducible smooth representation `π_p^∞`. An irreducible
   admissible representation embedded in `T` along `ofPlace` lands in the
   smooth vectors, so it is isomorphic to `π_p^∞`; conversely `π_p^∞` embeds.
   Thus the hypothesis says exactly that `π_p ≅ π'_p` for every finite
   `p ∉ bad`.
4. **Almost all places.** The set of places excluded is `bad` together with the
   finitely many infinite places, so the hypothesis of Theorem 5.1(c) holds.
5. **Conclusion.** Theorem 5.1(c) gives `π_v ≅ π'_v` at every place `v`. An
   isomorphism of irreducible unitary representations can be rescaled to a
   unitary one, since the invariant inner product on an irreducible unitary
   representation is unique up to a positive scalar; at almost all finite `v`
   it carries the unramified unit vector of `π_v` to that of `π'_v`. The
   restricted Hilbert tensor product of these unitary isomorphisms is a
   unitary equivalence `T ≅ T'`, which is a linear isometric equivalence
   intertwining the actions of `G(𝔸_F)`.

## Choices in the formulation

- The conclusion is an isometric equivalence, not the equality `T = T'`.
  Badulescu's multiplicity one theorem (Theorem 5.1(b)) together with 5.1(c)
  would give equality of the subspaces; the proposition neither states nor
  needs Theorem 5.1(b).
- The field is assumed totally complex instead of assuming that `A` is split
  at the infinite places; the first implies the second (step 1).
- The algebra is assumed nontrivial, so that it is a division algebra. For the
  algebra of a `CentralSimpleUnitaryData`, nontriviality follows from its
  dimension `D.dimension` and `D.rank_gt_one`, as in the proof of
  `CentralSimpleUnitaryData.isDivision_iff_isSimpleModule` (module
  `Langlands.Shimura.Unitary.DivisionCondition`).
- The local hypothesis is stated with `IsFiniteConstituent` at finite places
  only, so that it matches the hypotheses of
  `HarrisClozelInvolutionStabilityStatement` (module
  `Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement`).
  Step 3 identifies it with the isomorphism of local components.

## Boundary

This module states the proposition and does not prove it. It does not state
multiplicity one, the global Jacquet–Langlands correspondence of Badulescu's
Theorem 5.1(a), or the factorization of `T` into local components; these
appear only in the derivation above.
