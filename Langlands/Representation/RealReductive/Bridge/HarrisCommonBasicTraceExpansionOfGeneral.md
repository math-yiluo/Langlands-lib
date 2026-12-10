# The common basic trace expansion for the Harris similitude group from the general theory

Module `Langlands.Representation.RealReductive.Bridge.HarrisCommonBasicTraceExpansionOfGeneral`.

The Library statement `HarrisCommonBasicTraceExpansionStatement D C` (module
`Langlands.Shimura.PEL.HarrisCommonBasicTraceExpansion`) asks for one expansion of every
non-tempered Harris representation `P` with central character `χ⁻¹` in tempered representations
`Q i` and basic trace families `B j`, with integral coefficients, satisfying five clauses:
infinitesimal-character matching of the tempered terms, polynomial dependence of central
scalars along each family, constancy of the `K∞`-types of each family, a virtual relation of
`K∞`-types, and the trace identity on left `K∞`-finite tests. This module derives it for
`R = harrisSimilitude D C` from nine general statements on real reductive groups, following
Clozel–Delorme 1990, §5.2 (printed pp. 212–213) and the proof of Théorème 1 (printed p. 195):
the character of an irreducible admissible representation is an integral combination of
characters of basic representations with the same central and infinitesimal characters, and
each basic representation is either tempered or lies on a line of continuous parameters along
which the infinitesimal character varies polynomially (Knapp 1986, Proposition 8.22, gives the
infinitesimal character of an induced representation). Through the Library corollary
`harrisBasicTraceExpansion_of_common` the module also derives the basic trace expansion
`HarrisBasicTraceExpansionStatement D C ρ` from the same nine statements.

In the statements below, `Module.Finite ℚ A` is the instance `D.finite_rat`, and the subgroup
`⊤` of `G = AlgebraInvolution.Points σ ℝ` carries its Borel σ-algebra.

## Results (namespace `Langlands.RealReductive.Bridge`)

- `GKModule.hasInfinitesimalCharacterOnHarishChandraModule_of_isOfHilbertRepresentation hX hξ`:
  if a `(𝔤, K)`-module `X` is realized on a Hilbert representation `π`
  (`X.IsOfHilbertRepresentation π`) and has infinitesimal character `ξ`, then the
  Harish-Chandra space of `π` has infinitesimal character `ξ`. The realization is a linear
  equivalence compatible with the Lie algebra actions, and the Library lemma
  `HasSpecifiedInfinitesimalCharacter.of_surjective` transfers the scalars.
- `harrisCommonBasicTraceExpansion_of_general D C hS82 hS83 hS52 hS86 hS86' hS91 hS51 hS55 hHC :
  HarrisCommonBasicTraceExpansionStatement.{u,v,w,h} D C`, from the premises
  - `CharacterExpansionTraceStatement.{w,w,h} R` (expansion into basic representations),
  - `BasicImaginaryTemperedStatement.{w,w,h} R` (tempered decomposition at imaginary
    parameters),
  - `InductionBasicStatement.{w,w,h}` (induction of basic representations),
  - `KTypeMultiplicityStatement.{w,w,h} R` and `KTypeMultiplicityStatement.{w,w,max w h} R`
    (comparison of `K`-type multiplicities through the Grothendieck group, in the two universes
    the proof uses),
  - `InducedTraceHolomorphyStatement.{w,w,h} R` (holomorphy of induced traces),
  - `LanglandsDecompositionStatement.{w,w}`,
  - `InducedInfinitesimalCharacterStatement.{w,w,h}` (infinitesimal character of normalized
    induction),
  - `HarishChandraParameterExistenceStatement.{w}`.
- `HarrisCommonBasicTraceExpansionReductionStatement D C : Prop`: the implication from these
  nine statements, in this order and with these universes, to
  `HarrisCommonBasicTraceExpansionStatement.{u,v,w,h} D C`.
- `harrisCommonBasicTraceExpansionReduction D C`: the implication holds; it is the previous
  theorem.
- `harrisBasicTraceExpansion_of_general D C ρ hS82 … hHC :
  HarrisBasicTraceExpansionStatement.{u,v,w,a,h} D C ρ`, for every finite-dimensional algebraic
  representation `ρ` of `σ` over `L` on `W` (`[FiniteDimensional L W]`), from the same nine
  premises: `harrisBasicTraceExpansion_of_common` applied to the previous result.

## Proof of `harrisCommonBasicTraceExpansion_of_general`

1. Fixed inputs. The Library theorem `basicCentralCharacter R` gives
   `BasicCentralCharacterStatement` for `R`. The group `R` is of inner type
   (`connectedRealPointsInnerType` with `harrisSimilitudeConnectedRealPoints`), so
   `basicLinePolynomialInfinitesimalCharacter_of_induced`, applied to
   `InducedInfinitesimalCharacterStatement`, `HarishChandraParameterExistenceStatement` and
   `basicDataInfinitesimalCharacterData R hR hS51`, gives
   `BasicLinePolynomialInfinitesimalCharacter R`.
2. The expansion. Let `P` be non-tempered with central character `χ⁻¹`.
   `RealRepresentation.exists_expansionInput` gives a character of the positive scalars on `P`
   and an irreducible admissible isometric model `π` of the Hilbert representation of `P` with
   central character `χ⁻¹` whose split component acts through the inverse of
   `splitCharacterOfCenter D C χ`. `CharacterExpansionTraceStatement` applied to `π` gives
   coefficients `a j`, basic data `(P j, δ j, ν j)` with induced representations
   `π_j = π_{δ j, ν j}`, an infinitesimal character `ξ`, a module `X` realized on `π` and modules
   `Y j` realized on `π_j`, all with infinitesimal character `ξ`, the relation
   `[X] = ∑ j, a j • [Y j]` in the Grothendieck group, and the trace expansion
   `t = ∑ j, a j • t_j` on the zero group.
3. `RealRepresentation.lift_center_eq_of_isOfHilbertRepresentation` shows that the finite part
   of `P` is nonzero and that the Harris enveloping centre acts on it through
   `ξ ∘ harrisEnvelopingCenterMap`.
4. For each `j`, `exists_unifiedTermExpansion`, applied to `(P j, δ j, ν j)` with the
   infinitesimal character `ξ` on the Harish-Chandra space of `π_j` (first result), gives
   tempered representations `Q j k`, basic trace families `B j k` and points `ν' j k` with the
   five items described in the module
   `Langlands.Representation.RealReductive.Bridge.HarrisUnifiedTermExpansion`.
5. The witnesses are these terms over all `j`, re-indexed by `Fin (∑ j, m j)` and
   `Fin (∑ j, l j)` through `finSigmaFinEquiv`; the coefficient of `Q j k` and of `B j k` is
   `a j`.
6. Clause 1: each `Q j k` is tempered with central character `χ⁻¹`, and the Harris enveloping
   centre acts on its nonzero finite part and on that of `P` through the same scalars
   `ξ ∘ harrisEnvelopingCenterMap`, so `lift (Q j k).lie z = c • 1 ↔ lift P.lie z = c • 1`.
   Clauses 2 and 3 are items 2 and 3 of the term expansions.
7. Clause 4, the virtual relation, follows from `harrisCompactVirtualZero_of_finrank` (with
   `KTypeMultiplicityStatement.{w,w,h} R`). All terms have central character `χ⁻¹` (for the
   constituents of the families by `BasicTraceFamily.hasCentralCharacter_constituent`). For an
   irreducible `K`-type `τ`, `RealRepresentation.finrank_gkIntertwiners_eq_sum_of_expansion`
   (with `KTypeMultiplicityStatement.{w,w,max w h} R` and the Grothendieck relation) gives
   `m_τ(P) = ∑ j, a j * m_τ(π_j)`, and item 4 of the term expansions writes `m_τ(π_j)` as the sum
   of the multiplicities of the `Q j k` and of the constituents of the `B j k` at `0`. Regrouping
   the sums over the sigma types gives the relation.
8. Clause 5, the trace identity. Let `f` be a left `K∞`-finite test and `c` the traces of the
   tempered terms. The measure `μ` on `G₁` is carried to a Haar measure on the zero group by
   `normOneZeroGroupEquiv`, and the trace expansion of step 2 is applied to
   `harrisSimilitudeTestFunction D C f`. Uniqueness of traces (`HasTraceOn.unique`) and item 5
   of the term expansions give `t_j = ∑ k, c_{j,k} + ∑ k, (B j k).trace f (ν' j k)`. The trace of
   `P` is transported to that of `π` by `RealRepresentation.hasTrace_iff_hasTraceOn`,
   `hasTraceOn_map_normOneZeroGroupEquiv_iff` and the Library lemma
   `hasTraceOn_iff_of_linearIsometryEquiv`, and regrouping the sums gives the identity.
