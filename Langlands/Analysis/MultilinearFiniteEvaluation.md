# Finite evaluation laws over finitely many coordinates

The module `Langlands.Analysis.MultilinearFiniteEvaluation` combines evaluation laws
for integrals in single coordinates into a law for integrals over a product of finitely
many coordinates. It is measure theory and multilinear algebra only; it contains no
representation theory.

## Setting

`ι` is an index type with decidable equality. For each `i : ι` there are

- a measurable space `X i` with a measure `μ i`;
- a type `A i` of data and a complex vector space `P i`;
- an integrand `src i : A i → X i → P i` and a value `val i : A i → P i`.

`HasFiniteEvaluation μ src val i` is the finite evaluation law at `i`: for every
`d : ℕ`, every family `a : Fin d → A i` and every family `Λ : Fin d → Module.Dual ℂ (P i)`
of linear functionals, if `x ↦ ∑ j, Λ j (src i (a j) x)` is integrable for `μ i`, then

```
∫ x, ∑ j, Λ j (src i (a j) x) ∂μ i = ∑ j, Λ j (val i (a j)).
```

No topology on `P i` and no continuity of the functionals is involved; the law is
asked only of those finite families whose summed scalar integrand is integrable.

For a finite set `S` of indices, data `a : ∀ i, A i`, fixed vectors `c : ∀ i, P i` and a
point `x : ∀ i : S, X i`, `mixed src S a c x` is the family with coordinate
`src i (a i) (x i)` at `i ∈ S` and `c i` elsewhere, and `evaluated val S a c` is the
family with coordinate `val i (a i)` at `i ∈ S` and `c i` elsewhere.

## Results

`integral_sum_multilinear`: let every `μ i` be σ-finite and let the finite evaluation law
hold at every `i ∈ S`. Let `d : ℕ`, `a : Fin d → ∀ i, A i`, `c : Fin d → ∀ i, P i` and
`Λ : Fin d → MultilinearMap ℂ P ℂ`. If
`x ↦ ∑ j, Λ j (mixed src S (a j) (c j) x)` is integrable for the product measure
`Measure.pi fun i : S => μ i`, then its integral is
`∑ j, Λ j (evaluated val S (a j) (c j))`.

`integral_sum_multilinear_pi` is the case of a finite index type with every coordinate
integrated: if the law holds at every `i` and
`x ↦ ∑ j, Λ j (fun i => src i (a j i) (x i))` is integrable for `Measure.pi μ`, its
integral is `∑ j, Λ j (fun i => val i (a j i))`.

The supporting lemmas `integral_empty`, `mixed_union_apply`, `evaluated_update` and
`evaluated_union` give the case `S = ∅` and the coordinate bookkeeping of the induction
step.

## Proof

The proof is by induction on `S`. For `S = ∅` the product measure is the Dirac mass at
the unique point, and both sides are `∑ j, Λ j (c j)`.

For `insert b S` with `b ∉ S`, the measurable equivalence
`X b × (∀ i : S, X i) ≃ᵐ ∀ i : {b} ∪ S, X i` (from `MeasurableEquiv.piUnique` and
`MeasurableEquiv.piFinsetUnion`) carries `μ b ⊗ Measure.pi (μ ∘ S)` to the product
measure on `{b} ∪ S`. In the new variables the integrand at `(x, y)` is the integrand
for `S` at `y`, with the fixed vectors `c j` changed at `b` to `src b (a j b) x`.
Fubini's theorem (`integral_prod`) integrates `y` first. For almost every `x` the fibre
is integrable, and the induction hypothesis evaluates the inner integral as
`∑ j, L j (src b (a j b) x)`, where `L j` is the linear functional of the `b`-th
coordinate obtained from `Λ j` by fixing the other coordinates at
`evaluated val S (a j) (c j)` (`MultilinearMap.toLinearMap`). The function of `x` is
integrable, being almost everywhere equal to the integral of the fibres. The law at `b`
then gives `∑ j, L j (val b (a j b))`, which is
`∑ j, Λ j (evaluated val ({b} ∪ S) (a j) (c j))`.

For `integral_sum_multilinear_pi`, `MeasurableEquiv.piCongrLeft` along
`Equiv.subtypeUnivEquiv` identifies `Measure.pi μ` with the product measure on
`Finset.univ`; the fixed vectors play no role there.

## Use and provenance

The lemma is an internal tool. It is the iteration of a one-coordinate law over
finitely many coordinates by Fubini's theorem. The intended local laws are evaluation
laws for local intertwining integrals at finitely many places, for instance Shahidi's
p-adic operator, where
`Langlands.PadicField.TopologicalData.shahidiIntertwining_eval_finset` gives the
one-place law for finite sums of linear functionals of its sources. A global functional
of a tensor product over finitely many places is multilinear in the local factors, but
it is in general not a product of local functionals; the multilinear form of the result
covers this case.
