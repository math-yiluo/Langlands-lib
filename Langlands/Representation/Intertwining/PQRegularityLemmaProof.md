# The `PQ`-regularity lemma (Renard VII.3.3): proof

Module `Langlands.Representation.Intertwining.PQRegularityLemmaProof`.

The theorem `Langlands.Aubert.General.RepresentedParabolic.pqRegularityLemma`
has exactly the type `PQRegularityLemmaStatement.{u, v}` (module
`Langlands.Representation.Intertwining.PQRegularityLemmaStatement`,
[statement](PQRegularityLemmaStatement.md)). The universe `u` of the field and
the group schemes and the universe `v` of the representation carriers stay
independent, and the theorem has no hypothesis.

```
theorem pqRegularityLemma : PQRegularityLemmaStatement.{u, v}
```

## What is proved

For a nonarchimedean local field `k`, a connected reductive group `G` over `k`,
represented parabolics `P = MN` and `Q = MU` of `G` with the same Levi
subgroup `M` (`l ≫ p = lQ ≫ q`), a split component `a : A ⟶ M`, a smooth
complex representation `σ` of `M(F)`, representatives `z w̄` of the double
cosets `P(F) \ G(F) / Q(F)` and intersection data `D w̄ h` at the
representatives of the double cosets strictly below `1̄` in the Bruhat
relation, the three parts of the Lemma of Renard VII.3.3 hold:

1. `σ` is `PQ`-regular (`I_σ + I^{PQ}_σ = ℂ[A(F)]`) if and only if
   `I_σ + ⋂_{w̄ < 1̄} I^{Q,w̄}_σ = ℂ[A(F)]`, the ideal `I^{Q,w̄}_σ` being the
   kernel of the action of `ℂ[A(F)]` on the full graded piece
   `i^M_{Q'} ∘ ι ∘ r^M_{P'}(σ)` of `D w̄ h`;
2. if `σ` is `PQ`-regular, then for every `w̄ < 1̄` no exponent of `A(F)` on
   `σ` is a generalized weight of `A(F)` on that graded piece;
3. if `σ` has finite length and the disjointness of 2 holds for every
   `w̄ < 1̄`, then `σ` is `PQ`-regular.

The statement page records how these objects correspond to Renard's and where
the Lean statement departs from the printed one.

## Proof

The proof is one application of two published theorems:

```
pqRegularity_admissible_reduction.{u, v}
  Langlands.Aubert.General.rationalPointsFiniteLengthAdmissible.{u, v}
```

- `Langlands.Aubert.General.RepresentedParabolic.pqRegularity_admissible_reduction`
  (module `Langlands.Representation.Intertwining.PQRegularityAdmissibleReduction`,
  [page](PQRegularityAdmissibleReduction.md)) proves
  `PQRegularityAdmissibleReductionStatement.{u, v}`, which is by definition the
  implication
  `RationalPointsFiniteLengthAdmissibleStatement.{u, v} → PQRegularityLemmaStatement.{u, v}`.
  Its proof obtains parts 1 and 2 unconditionally from
  `pqRegularity_predecessorCriteria`. For part 3 it filters the regularity
  quotient `(r^G_Q ∘ i^G_P / F^{<1̄}_{PQ})(σ)` by the graded pieces of the
  geometric lemma, uses the premise to make the finite-length `σ` admissible,
  deduces from the admissibility (VI.6.1) and finite type (VI.1.3) of Jacquet
  modules that `A(F)` acts on every graded piece through a finite-dimensional
  quotient of `ℂ[A(F)]`, and concludes with
  `pqRegularity_of_disjoint_weights`.
- `Langlands.Aubert.General.rationalPointsFiniteLengthAdmissible` (module
  `Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof`,
  [page](../Aubert/General/RationalFiniteLengthAdmissibleProof.md)) proves
  `RationalPointsFiniteLengthAdmissibleStatement.{u, uV}` for all universes
  `u` and `uV`: every finite-length smooth complex representation of the
  rational points of a connected reductive group over a nonarchimedean local
  field is admissible (Renard VI.6.3, the direction "finite length ⇒
  admissible"). It is applied at `uV = v`.

Both theorems are used at the same universes `u` and `v` as the target, so the
premise of the reduction is exactly the statement the second theorem proves,
and the conclusion of the reduction is exactly the target. The admissibility
premise is applied inside the reduction to the Levi subgroup `M`, which is
connected reductive by `hl.isConnectedReductive`; the topology
`leviPointTopology l hl` that the target fixes on `M(F)` is the canonical
point topology of `M` itself, the topology of the premise.

The check of the theorem reports the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French version
dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques` (SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`): VII.3.3,
the ideals `I_σ`, `I^{PQ}_σ`, `I^{Q,w̄}_σ` and the Lemma, printed pp.233–234 /
PDF pp.239–240, with its proof continuing to printed p.235 / PDF p.241. The
Lean proof follows the route of the reduction described above rather than
Renard's argument with normalized exponents; the finite-length hypothesis of
part 3 enters through admissibility (Renard VI.6.3, printed pp.178–179).

## Dependencies

The module imports `Langlands.Representation.Intertwining.PQRegularityAdmissibleReduction`
and `Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof`.
It adds no definition and no lemma of its own. The statement's Lean/Markdown
pair and the modules it imports are unchanged.
