# Change of the Weyl representative

Module `Langlands.Endoscopy.Classification.RepresentativeChange`.

## Source

Kaletha, Mínguez, Shin, White, *Endoscopic classification of representations: inner
forms of unitary groups* (arXiv:1409.3731, literature `kmsw-1409-3731`), §2.5, proof of
Lemma 2.5.1 (`lem:iopind` in `chap2.tex`). The normalized self-intertwiner is
`R_P(u♮) = 𝓘_P(π(u♮)) ∘ l_P(w) ∘ R_{w⁻¹P|P}`, where `l_P(w)` is translation by the
representative `w̆` of the Weyl element. When the representative is replaced by
`d w̆` with `d` in the Levi `M`, the proof records

- `l_P(w)' = δ_P^{1/2}(d⁻¹) · 𝓘_P(w̆π(d⁻¹)) ∘ l_P(w)` (unpaired part),
- `π(u♮)' = π(d) ∘ π(u♮)` (extension),

and concludes that the paired operator changes only by a scalar built from modulus
characters. The module proves these identities on the sections of the Library's
normalized induction `ParabolicModel.ind`.

## Setting

`A : ParabolicModel G M` gives the parabolic `A.P`, the Levi projection `A.project`, its
section `A.lift : M →* A.P` and the normalizing character `A.half` (the role of
`δ_P^{1/2}`). A section `F` of `A.ind τ` is a function `G → V` with
`F(p g) = A.half(p) • τ(A.project p) (F g)` for `p ∈ A.P`. The abbreviation
`ParabolicModel.halfAt A l` is `A.half (A.lift l)`, a unit of `ℂ`.

## Results

- `ParabolicModel.section_lift_mul`: `F(lift(l) g) = halfAt(l) • τ(l) (F g)`. This is the
  covariance of the section at `lift(l) ∈ P`, using `project (lift l) = l`.
- `ParabolicModel.section_lift_inv_mul`: `F(lift(l)⁻¹ g) = halfAt(l)⁻¹ • τ(l⁻¹) (F g)`.
- `ParabolicModel.translated_apply` (unpaired part): if two families of sections satisfy
  `N' f (g) = N f (lift(l)⁻¹ g)` for all `f, g`, then
  `N' f (g) = halfAt(l)⁻¹ • τ(l⁻¹) (N f (g))`. Here `N` takes values in `A.ind τ`. This is
  KMSW's formula for `l_P(w)'` with `d = lift(l)`, `τ = w̆π`.
- `ParabolicModel.paired_translate`: for a `ℂ`-linear intertwiner `E : τ → σ`,
  `σ(l) (E (F(lift(l)⁻¹ g))) = halfAt(l)⁻¹ • E (F g)`. The factor `σ(l)` cancels
  `τ(l⁻¹)` through the intertwining property `E ∘ τ(l⁻¹) = σ(l⁻¹) ∘ E`.
- `ParabolicModel.Operator.selfMap_apply`: the paired self-intertwiner
  `ParabolicModel.Operator.selfMap` of `T` evaluates as `E(N f (g))`, with `N` the
  normalized map and `E` the extension of `T`.
- `ParabolicModel.Operator.selfMap_change` (paired part): let `T` and `T'` be operators
  for two lifts `w`, `w'` on the same `π`. Assume that the normalized map of `T'` is that
  of `T` translated by `lift(l)⁻¹`, and that the extension of `T'` is `π(l)` composed
  with that of `T`. Then for all `f, g`,
  `(T'.selfMap f)(g) = halfAt(l)⁻¹ • (T.selfMap f)(g)`.

The lemmas do not assume any relation between the lifts `w` and `w'`. In the source,
`w'.rep = lift(l) · w.rep` and both families come from the same integral formula. The
two value identities in `selfMap_change` are the hypotheses that encode this; they are
the two displayed formulas above. The remaining scalar `halfAt(l)⁻¹` is the factor that
the source absorbs into the normalization of `R_{w⁻¹P|P}` (KMSW, equation
`eq:iop1xc`). The lemmas are pointwise identities of values of sections. No
smoothness or analytic property of the operators is used.

## Proofs

`section_lift_mul` unfolds the covariance condition of `Representation.coindV`
(`F.1.property`) at `A.lift l` together with `Langlands.twist` and `A.section_eq`.
`section_lift_inv_mul` rewrites `lift(l)⁻¹ = lift(l⁻¹)` and `half(lift l⁻¹) =
half(lift l)⁻¹` (`map_inv`). `paired_translate` pulls the scalar through `E` and `σ(l)`,
moves `τ(l⁻¹)` across `E` by `isIntertwining`, and cancels `σ(l) σ(l⁻¹)`.
`selfMap_apply` holds by definition, and `selfMap_change` combines it with
`paired_translate`.
