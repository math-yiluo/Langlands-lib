# Specialization under the strict chart base change

Module `Langlands.Correspondence.Laumon.StrictTraitBaseChangeSpecialization`. The theorem
`Langlands.Henniart.Laumon.strictChartBaseChangeSpecialization_proof` proves
`Langlands.Henniart.Laumon.StrictChartBaseChangeSpecializationStatement`
(module `Langlands.Correspondence.Laumon.StrictTraitBaseChange`) for all its parameters: ring
maps `r : A₀ →+* A₁`, `ι₀`, `ι₁` to the strict end ring with `ι₁ ∘ r = ι₀`, a chart
`f : X ⟶ Spec A₀`, coefficients `Λ` and a complex `B` on `X`. The statement page
`StrictTraitBaseChange.md` gives its meaning and sources. Write `c` for the
identification `strictChartBaseChangeIso r f ι₀ ι₁ h` of the strict charts, `b` for its
restriction `strictChartBaseChangeSpecial` to special fibres, `φ` for the morphism of
nearby-cycles models `strictChartBaseChangeModelHom`, and `e` for the identification
`strictChartBaseChangeInputIso` of the two pullbacks of `B`.

The proof uses two properties of `chartSpecialization`, the first clause and the first half
of the third clause of `Langlands.Henniart.Laumon.NearbySpecializationNaturalityStatement`:

- `hnat`: naturality of `chartSpecialization Λ g K` in the complex `K`;
- `hexch`: for a morphism of chart models `φ` over `a` and `a'` with total map `a` and a
  commutative square `sq` of special fibres, `La'^*` of the specialization of `K`, followed
  by the pullback exchange of `φ` at `K`, equals the comparison of `sq` at `K` followed by
  the specialization of `La^* K`.

The private theorem `strictChartBaseChangeSpecialization_of_naturality` takes `hnat` and
`hexch` as hypotheses, written exactly as in that statement for the fixed `Λ` and `k`, and
proves the statement from them. The main theorem supplies them as the components `.1` and
`.2.2.1 … .1` of the theorem `Langlands.Henniart.Laumon.nearbySpecializationNaturality`
(module `Langlands.Correspondence.Laumon.NearbySpecializationProof`), which proves
`NearbySpecializationNaturalityStatement`. Taking the clauses from that theorem, and not from
the standalone theorems of the same module, gives hypotheses whose terms are those of the
statement itself, nested proofs included.

## Invertibility

- The maps `strictChartBaseChangeSpecial`, `strictChartBaseChangeStrictGeneric` and
  `strictChartBaseChangeGeneric` are `pullback.map`s whose components are `c.hom`, identities,
  and (for the geometric generic fibre) `strictChartBaseChangeStrictGeneric`. They are
  isomorphisms by Mathlib's instance `pullback.map_isIso`.
- The total map of `φ` is `c.hom` and its generic map is `strictChartBaseChangeGeneric`, so
  its pullback exchange is invertible by weil-conjectures'
  `NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isIso`.
- The comparison of special restrictions is the square comparison followed by `Li₁^*` of
  `e.hom`, and the comparison of nearby cycles is the pullback exchange followed by `Ψ₁` of
  `e.hom`. Both are composites of isomorphisms (private lemmas
  `isIso_specialInputComparison` and `isIso_nearbyInputComparison`).

## The specialization square

The private lemma `chartSpecialization_inputComparison_square` proves the square for an
arbitrary morphism `φ` of chart models over `a`, a commutative square `sq` of special
fibres and an identification `e : La^* K₀ ≅ K₁` of inputs:

`La'^*(sp(K₀)) ≫ (α_φ(K₀) ≫ Ψ₁(e)) = (θ_sq(K₀) ≫ Li₁^*(e)) ≫ sp(K₁)`,

where `sp` is `chartSpecialization`, `α_φ` the pullback exchange and `θ_sq` the square
comparison. The parenthesized factors are, by definition, the comparison of nearby cycles
`nearbyInputComparison Λ φ e` on the left and the comparison of special restrictions
`specialInputComparison Λ sq e` on the right; in the strict base change they are
`strictChartBaseChangeNearby` and `strictChartBaseChangeSpecialRestriction`. So the left path
is `La'^*` of the original specialization arrow followed by the nearby-cycles comparison, and
the right path is the special-restriction comparison followed by the new specialization
arrow. The proof is the abstract chase `specialization_square_chase`. `hexch` at `K₀` gives
`La'^*(sp(K₀)) ≫ α_φ(K₀) = θ_sq(K₀) ≫ sp(La^* K₀)`, and `hnat` for `e.hom` gives
`sp(La^* K₀) ≫ Ψ₁(e) = Li₁^*(e) ≫ sp(K₁)`.

`strictChartBaseChangeSpecialization_of_naturality` applies this lemma to `φ`, the square of
special fibres of `strictChartBaseChangeSpecialRestriction` (whose sides `pullback.fst` are
the special inclusions of the two models) and `e`. Stating the square generically and
instantiating it once keeps elaboration away from comparing the derived-category types of the
chart models with those of the derived pullbacks at each step. The proofs use the private
declarations `CoefficientDerivedCategory`, `derivedPullback`, `originalInput`,
`extendedInput`, `inputComparison`, `specialInputComparison` and `nearbyInputComparison` of
the statement module through `open private`. The theorems with these hypotheses and the main
theorem use `maxHeartbeats 200000`.

The main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
