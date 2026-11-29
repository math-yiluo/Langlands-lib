# Finite length of supercuspidal induction from the geometric lemma

This module proves, under explicit premises, the finite-length conjunct of
the VI.5.4 Theorem `LeviSupercuspidalInductionAssociationStatement`. The
represented geometric lemma, VI.5.3 (ii) or VI.5.2, and VI.2.1 are hypotheses
of its theorems; the module proves none of the propositions of VI.5.2–VI.5.4
by itself.

The source is David Renard, *Représentations des groupes réductifs p-adiques*,
French edition dated 9 July 2026, VI.5.4 Theorem and the first part of its
proof, printed pp.173–174 / PDF pp.179–180. The registered source is
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

## Statement

`LeviSupercuspidalInductionFiniteLengthStatement` is the first conjunct of
`LeviSupercuspidalInductionAssociationStatement`, with the same binders: every
nonarchimedean local field `k : Type u`, every connected reductive `G` with the
canonical point topology and the explicit local-compactness and
nonarchimedean-group instances, every actual rational parabolic `p`, rational
Levi `l` and matching geometric unipotent radical `r` with the multiplication
isomorphism, and every irreducible `ρ : SmoothRep.{0, u, v}` of `M(k)` whose
normalized Jacquet modules vanish along every proper actual parabolic of `M`.
The conclusion is an actual finite composition series of
`SmoothRep.toRep.obj ((leviInductionFunctor p l r hp hr hl hmul).obj ρ)`. No
standardness, admissibility or Weyl-group hypothesis appears.

## Main theorems

- `leviSupercuspidalInductionFiniteLength_of_inputs` proves the statement from
  `RepresentedGeometricLemmaStatement.{u, v}`,
  `LeviJacquetInductionNoSupercuspidalStatement.{u, v}` (VI.5.3 (ii)) and
  `LeviCuspidalEmbeddingStatement.{u, max u v}` (VI.2.1 at the carrier universe
  of the induced representation).
- `leviSupercuspidalInductionFiniteLength_of_geometricLemma` replaces the
  VI.5.3 (ii) premise by VI.5.2, `LeviInductionNoSupercuspidalSubquotientStatement.{u, v}`,
  through the published deduction `leviJacquetInductionNoSupercuspidal_of_geometricLemma`
  (module `LeviJacquetNonSupercuspidalReduction`).

## Proof

Renard bounds the length by the sum of the lengths of the Jacquet modules along
one standard parabolic for each standard Levi conjugate to `M`. The Lean proof
keeps this counting but does not use standard Levis or Weyl groups.

1. **A finite family of parabolics.** Choose a maximal split torus `i` and a
   generic cocharacter `ν` (published
   `RationalPointFamily.exists_maximalSplitTorus_genericCocharacter`). By the
   proved `parabolicDynamic`, the range of every actual parabolic is a dynamic
   parabolic. By the proved `standardParabolicClassification`, every dynamic
   parabolic is the preimage of a standard parabolic `standardParabolic i ν J`
   under an inner automorphism, for some `J ⊆ simpleRelativeRoots i ν`. For
   each such `J` for which some actual parabolic in that class has a Levi
   isomorphic to `M`, one such datum is chosen (the structure
   `RepresentedParabolicDatum`). The simple roots are finite
   (`IsSplitTorus.finite_simpleRelativeRoots`), so this family is finite and is
   enumerated by `Fin n`.
2. **Detection.** Let `A` be an irreducible actual subquotient of `i_P^G ρ`.
   VI.2.1 gives an actual parabolic `Q'` with Levi `L'`, a nonzero Jacquet
   module `r_{Q'} A`, and an irreducible supercuspidal quotient `σ` of it.
   Exactness of the represented Jacquet functor (the proved
   `leviParabolicFunctorsExact`) and `ExactSmoothTransport.map_isSubquotient`
   make `r_{Q'} A` a subquotient of `r_{Q'} i_P^G ρ`, so `σ` is an irreducible
   supercuspidal subquotient of it (`smoothSubquotientTransitivity`). VI.5.3 (ii)
   then forces `M` and `L'` to be conjugate, so the class of `Q'` belongs to the
   family.
3. **Transport within a class.** `nontrivial_leviJacquet_of_range_eq_comp_innerIso`
   (module `LeviSupercuspidalInductionDetection`, together with
   `range_comp_iso_hom_eq_comap` and `range_eq_range_comp_innerIso_of_comap`)
   shows that a nonzero normalized Jacquet module along one parabolic gives a
   nonzero one along any parabolic whose range is a `G(k)`-conjugate. The
   ambient radical image depends only on the range of the parabolic (published
   `parabolicRadical_range_eq`), so the radical points of the second parabolic
   are the conjugates of those of the first (`mem_pointImage_comp_innerIso`).
   Translation by the conjugating point is a linear equivalence of the actual
   coinvariant carriers (`coinvariantsTranslateEquiv`). The Levi and radical
   presentations of the two parabolics may differ. The conjugating point is
   computed in `range_eq_range_comp_innerIso_of_comap` from
   `range_comp_iso_hom_eq_comap`, `innerIso_inv_hom` and `innerIso_mul_hom`.
4. **Counting.** For each family member, the geometric lemma supplies actual
   intersection data and an actual gluing of `r_Q i_P` from its pieces. The
   published `hasRepresentedJacquetLengthWitness_of_geometricBudget` combines
   these with the outer-Levi isomorphisms, irreducibility and supercuspidality
   of `ρ`, and the detection of step 2, into a `HasRepresentedJacquetLengthWitness`.
   `exists_hasCompositionSeriesLength_of_hasRepresentedJacquetLengthWitness`
   applies the published `exactFamilyLengthBound` to that witness and returns
   the actual composition series. The induced representation is not assumed to
   have finite length.

## Scope

All field and carrier universes, the canonical topologies, the actual
parabolic, Levi and radical data and the written-out supercuspidality condition
are those of the target statement. The three premises are full published
propositions, not weakened surrogates. This module proves none of them.
