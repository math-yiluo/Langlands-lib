# The exceptional outer equation on the conjugate cell

Module: `Langlands.Endoscopy.Tempered.OuterEquationApplication`. Its declarations lie in the
namespaces `Langlands.Endoscopy.GenericIntertwining` and `Langlands.Endoscopy.Tempered`.

## Setting

`G` is a locally compact nonarchimedean topological group; from the analytic part on it carries a
Borel measurable structure (`[MeasurableSpace G] [BorelSpace G]`, needed by the conjugate Jacquet
cell of `Tempered.OuterConjugateCell`). `U` is a subgroup of `G` with a character
`χ : U →* ℂˣ`, and `δ` is an element of `G` such that `δ` and `δ⁻¹` preserve `U` and `χ`
(`Outer.Preserves`; for an involution `Outer.Preserves.inv_of_sq` gives the second from the
first). `P` is a parabolic decomposition, `u : Lift P P` a lift, `τ` a representation of the Levi
`P.M` on `V` and `T : P.ind τ → P.ind (u.act τ)` an intertwining map.

From `Tempered.OuterConjugateCell` the module uses the conjugate parabolic `P.conj δ`, the
conjugator `P.conjugator δ : Conjugator P (P.conj δ)` with representative `δ`, the conjugate
Jacquet cell `C.conj δ _` with its conjugation `C.conjEquiv δ _`, and the functional
`P.conjFunctional δ hδ' Λ₀` on the sections of `P.conj δ`, which takes the value `Λ₀ f` at the
conjugate section of `f`. `Tempered.JacquetValue C χ P τ ω Λ` says that `Λ` is the value at `0` of
a continued Jacquet integral on the cell `C` along some line through `τ`.

`Lift.ExceptionalEquation w ε π R Ωε Ωw` (from `GenericIntertwining.Equations`) is the
exceptional equality of AGIKMS Theorem 1.8.1(1): `Ωw ∘ R = Ωε ∘ L(ε)`, where `L(ε) = ε.left π` is
left translation by the representative of `ε`. `Lift.WhittakerEquation w π R Ω Ωw` is the
nonexceptional equality `Ωw ∘ R = Ω` of the same theorem. `Lift.Comparison` is the operator
comparison along a line used for the specialization of §2.1, and `Lift.Comparison.exceptional`
derives the exceptional equation from it and a continuation on the conjugate parabolic.

## Contents

### Group theory and the conjugate functional (namespace `GenericIntertwining`)

- `conjugateSubgroup_eq_self`: if `g ∈ K`, then `conjugateSubgroup g K = K`.
- `Parabolic.translateFunctional D g hg Λ`: for `hg : Outer.Preserves g⁻¹ U χ` and a Whittaker
  functional `Λ` for `U` and `χ` on `D.ind π`, the Whittaker functional `Λ ∘ I(g⁻¹)` on the same
  space, where `I = D.ind π` (`translateFunctional_apply`).
- `Parabolic.conjFunctional_left`: after left translation by `g`, the conjugate functional is the
  original functional after right translation by `g⁻¹`:
  `(D.conjFunctional g hg Λ) (L(g) f) = Λ (I(g⁻¹) f)`.
- `Parabolic.conjFunctional_comp_left`: the same as an equality of linear forms,
  `(D.conjFunctional g hg Λ) ∘ L(g) = D.translateFunctional g hg Λ`.
- `Parabolic.exceptionalEquation_conjFunctional_iff`: for a lift `w : Lift D D`, the exceptional
  equation for the conjugator `D.conjugator g` and the functional `D.conjFunctional g hg Λ₀`
  holds exactly when the Whittaker equation
  `w.WhittakerEquation π R (D.translateFunctional g hg Λ₀) Λ`, that is `Λ ∘ R = Λ₀ ∘ I(g⁻¹)`,
  holds.
- `Parabolic.whittakerEquation_translateFunctional_iff`: that Whittaker equation holds exactly
  when `Λ (R f) = Λ₀ (I(g⁻¹) f)` for every section `f`.

### The analytic route (namespace `GenericIntertwining`)

- `Lift.Comparison.exceptional_conj`: let `Ω` be continued on the cell `C` for the subgroup `K`
  along the line `π` (`C.Continues χ D K π ω Ω S A`), let `δ ∈ K`, and let `h` be a comparison
  `w.Comparison K π J R Λ Ωw c r s S` whose source functional is
  `Λ z = D.translateFunctional δ hδ' (Ω z) = Ω z ∘ I(δ⁻¹)`. If
  `c * r → 1` at `0` (punctured), then
  `w.ExceptionalEquation (D.conjugator δ) (π 0) (R 0) (D.conjFunctional δ hδ' (Ω 0)) (Ωw 0)`.

### `OuterEquationData` (namespace `Tempered`)

- `outerEquationData_of_jacquetValue`: let `C : JacquetCell U`, let `Λ₀` be a Jacquet value on `C`
  at `τ` and `Λ` a Jacquet value on `C` at `u.act τ`, both for `ω`. Assume `u.rep ∉ H`,
  smoothness of `τ` inflated to `P.P`, `P.P` closed, `δ` and `δ⁻¹` preserving `U` and `χ`,
  `C.long ∈ H`, `C.domain` closed, the open embedding `(p, n) ↦ p * C.long⁻¹ * n` of
  `P.P × C.domain`, the open kernel of `χ` on `C.domain`, and the exceptional equation
  `u.ExceptionalEquation (P.conjugator δ) τ T (P.conjFunctional δ hδ' Λ₀) Λ`. Then
  `Tempered.OuterEquationData H U χ δ P u τ T ω` holds.
- `outerEquationData_of_translate`: the same with the exceptional equation replaced by the
  Whittaker equation `u.WhittakerEquation τ T (P.translateFunctional δ hδ' Λ₀) Λ`, that is
  `Λ ∘ T = Λ₀ ∘ I(δ⁻¹)`.
- `outerEquationData_of_comparison`: `OuterEquationData H U χ δ P u (π 0) (R 0) ω` from the
  continuation of `Ω` on `C` for a subgroup `K` that contains `δ` and `C.long`, a Jacquet value
  of `Ωw 0` on `C` at `u.act (π 0)`, a comparison along `π` with source functional
  `Ω z ∘ I(δ⁻¹)` and `c * r → 1`, and the same conditions on `u`, `π 0`, `P` and `C`. The
  Jacquet value at `π 0` is `Ω 0`, witnessed by `K` and the continuation itself.

## Proof

`conjugateSubgroup_eq_self` uses `mem_conjugateSubgroup` (`x ∈ g K g⁻¹ ↔ g⁻¹ * x * g ∈ K`) and
closure of `K` under products and inverses. For `translateFunctional`, let `n ∈ U`;
`Outer.Preserves g⁻¹ U χ` gives `m ∈ U` with `g⁻¹ n = m g⁻¹` and `χ m = χ n`, so
`Λ (I(g⁻¹) I(n) v) = Λ (I(m) I(g⁻¹) v) = χ(n) Λ (I(g⁻¹) v)`. `conjFunctional_left` unfolds
`conjFunctional`, which is `Λ ∘ I(g⁻¹) ∘ L(g)⁻¹`, and cancels `L(g)⁻¹ ∘ L(g)`. The equivalence
with the Whittaker equation rewrites the right side of the exceptional equation by
`conjFunctional_comp_left`; the pointwise form compares linear forms pointwise.

`Lift.Comparison.exceptional_conj` applies `JacquetCell.Continues.conj` (from
`Tempered.OuterConjugateCell`) to the continuation of `Ω`, which gives a continuation on the cell
`C.conj δ _`, the parabolic `D.conj δ`, the subgroup `conjugateSubgroup δ K` and the functionals
`D.conjFunctional δ hδ' (Ω z)`. Since `δ ∈ K`, that subgroup is `K`. The source functional of the
comparison is rewritten by `conjFunctional_comp_left` (backwards) into the form
`(D.conjFunctional δ hδ' (Ω z)) ∘ L(δ)` that `Lift.Comparison.exceptional` takes; that theorem,
with `δ ∈ K` as the membership of the representative, gives the equation.

`outerEquationData_of_jacquetValue` supplies the existential of `OuterEquationData` with
`Q = P.conj δ`, `ε = P.conjugator δ`, `C' = C.conj δ _` and `q = C.conjEquiv δ _`; the conditions
`ε.rep = δ`, `C'.long = δ * C.long * δ⁻¹` and `q n = δ * n * δ⁻¹` hold by definition,
`JacquetCell.measurePreserving_conjEquiv` gives the measure, and `Tempered.JacquetValue.conj` gives
the Jacquet value of `P.conjFunctional δ hδ' Λ₀` on `C'`. `outerEquationData_of_translate` uses
`exceptionalEquation_conjFunctional_iff`, and `outerEquationData_of_comparison` uses
`Lift.Comparison.exceptional_conj`.

## Use and source

In AGIKMS (Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3), Appendix D.2 states the
generic-action premise, and Remark D.2.2 (tex label `appa-o1`) treats the full orthogonal group
`O_{2n}` with test functions and `u` taken for `SO_{2n}`. In the Library the outer branch of the
Whittaker normalization, `Tempered.SignedOuterNormalizationStatement`, takes
`Tempered.OuterEquationData` as its analytic and geometric input for every inducing class. This
module produces that input from Jacquet values on a single cell `C`, the exceptional equation of
Theorem 1.8.1(1) for the conjugate functional, and the conditions on `C`, the lift and the
parabolic; with `outerEquationData_of_comparison`, the exceptional equation itself comes from the
comparison along a line of §2.1. The equivalence of the exceptional equation for the conjugate
functional with the Whittaker equation `Λ ∘ T = Λ₀ ∘ I(δ⁻¹)` and these applications are derived
for this Library and are not taken from a written proof.
