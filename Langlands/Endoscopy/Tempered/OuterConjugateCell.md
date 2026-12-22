# The conjugate parabolic and the conjugate Jacquet cell

Module: `Langlands.Endoscopy.Tempered.OuterConjugateCell`. Its declarations lie in the
namespaces `Langlands.Endoscopy.Outer`, `Langlands.Endoscopy.GenericIntertwining` and
`Langlands.Endoscopy.Tempered`.

## Setting

`G` is a group; from the parabolic part on it is a locally compact nonarchimedean topological
group, and from the Jacquet cells on it carries a Borel measurable structure. `g` is an element of
`G`, and `conjugateSubgroup g H = g H g⁻¹` is the conjugate subgroup of
`Aubert.General.ConjugateParabolic`. `U` is a subgroup of `G` with a character `χ : U →* ℂˣ`, and
`Outer.Preserves g U χ` (from `Outer.WhittakerTraceStatement`) says that for every `u ∈ U` there
is `v ∈ U` with `g * u = v * g` and `χ v = χ u`.

A `JacquetCell U` (from `GenericIntertwining.Jacquet`) is a subgroup `opp`, an element `long`, a
subgroup `domain ≤ U` with `n ∈ domain ↔ long⁻¹ * n * long ∈ opp`, and a Haar measure `μ` on
`domain`. Its integrand at a section `f` of the induced representation `D.ind π` is
`n ↦ ω (f (long⁻¹ * n)) * χ(n)⁻¹`. `JacquetCell.Continues χ D K π ω Ω S A` says that the Jacquet
integrals of the line `z ↦ π z` converge on the open set `A`, where they give the Whittaker
functionals `Ω z`, and continue holomorphically on the connected open set `S ∋ 0`, tested on
families of sections that are constant on the compact open subgroup `K` (`GenericIntertwining.Flat`);
`K` also satisfies `G = D.P K`. `Tempered.JacquetValue C χ D τ ω Λ` (from
`Tempered.ClassicalGenericActionStatement`) says that `Λ` is the value at `0` of such a
continuation along some line through `τ`, for some `K` that contains `C.long`.

## Contents

### Conjugation and the Whittaker datum (namespace `Outer`)

- `Preserves.conj_mem`: if `g` preserves `U` and `χ`, then `g * n * g⁻¹ ∈ U` for every `n ∈ U`.
- `Preserves.conj_character`: under the same hypothesis, `χ (g * n * g⁻¹) = χ n`.
- `Preserves.inv_of_sq`: if `g` preserves `U` and `χ` and `g ^ 2 = 1`, then so does `g⁻¹`.

### Conjugate subgroups and the conjugate parabolic (namespace `GenericIntertwining`)

- `conj_mem_conjugateSubgroup`: `g * x * g⁻¹ ∈ g H g⁻¹ ↔ x ∈ H`; `coe_conjugateSubgroup`:
  `g H g⁻¹` is the image of `H` under `x ↦ g * x * g⁻¹`.
- `conjugateSubgroup_isCompact`, `conjugateSubgroup_isOpen`: conjugation by `g` keeps a subgroup
  compact or open.
- `Parabolic.conj D g`: the parabolic decomposition with parabolic `g D.P g⁻¹`, Levi `g D.M g⁻¹`
  and unipotent radical `g D.N g⁻¹`; the splitting is `D.split.conjugate g` and closedness comes
  from `isClosed_conjugateSubgroup`.
- `Parabolic.conjugator D g : Conjugator D (D.conj g)`, the conjugator with representative `g`
  (`Parabolic.conjugator_rep`). Its action `(D.conjugator g).toLift.act π` is the representation
  `m ↦ π (g⁻¹ * m * g)` of the conjugate Levi.
- `Parabolic.ind_ind`: right translation in `D.ind π` is multiplicative.
- `Parabolic.conjSection g π f`: the section `(D.conjugator g).left π (D.ind π g f)` of the
  conjugate parabolic; `conjSection_eval` says that its value at `x` is `f (g⁻¹ * x * g)`.
  `conjSectionInv` is its inverse (`conjSection_conjSectionInv`, `conjSectionInv_conjSection`),
  with value `f (g * x * g⁻¹)` at `x` (`conjSectionInv_eval`).
- `Parabolic.conjFunctional g hg Λ`, for `hg : Outer.Preserves g⁻¹ U χ` and a Whittaker functional
  `Λ` for `U` and `χ` on `D.ind π`: the Whittaker functional on the induced representation of the
  conjugate parabolic that takes the value `Λ f` at `conjSection g π f`
  (`conjFunctional_conjSection`). It is `Λ ∘ D.ind π g⁻¹ ∘ ((D.conjugator g).left π)⁻¹`; the
  Whittaker property uses `hg` to move `n ∈ U` past `g⁻¹`.

### The conjugate Jacquet cell (namespace `GenericIntertwining.JacquetCell`)

Let `h : ∀ n ∈ C.domain, g * n * g⁻¹ ∈ U`.

- `JacquetCell.domainConj C g : C.domain ≃ₜ* g C.domain g⁻¹`, conjugation by `g`.
- `JacquetCell.conj C g h : JacquetCell U`: opposite radical `g C.opp g⁻¹`, representative
  `g * C.long * g⁻¹`, domain `g C.domain g⁻¹`, and the image measure of `C.μ` under
  `domainConj`, which is again a Haar measure.
- `conjEquiv C g h : C.domain ≃ₜ* (C.conj g h).domain`, with `conjEquiv_apply`
  (`conjEquiv n = g * n * g⁻¹`), `conj_long` (`(C.conj g h).long = g * C.long * g⁻¹`) and
  `measurePreserving_conjEquiv` (it carries `C.μ` to `(C.conj g h).μ`).
- `conj_data`: these three facts together, in the form of the corresponding hypotheses of
  `Tempered.OuterJacquetTestStatement` and conditions of `Tempered.OuterEquationData`, with
  `q = conjEquiv C g h` and representative `g`.
- `conj_integrand`: if `χ (g * n * g⁻¹) = χ n` on `C.domain`, the integrand of the conjugate cell
  for the conjugate parabolic and representation, at `conjSection g π f` and at `conjEquiv n`,
  equals the integrand of `C` at `f` and `n`.
- `Continues.conj`: under that condition and `hg : Outer.Preserves g⁻¹ U χ`, from
  `C.Continues χ D K π ω Ω S A` one gets
  `(C.conj g h).Continues χ (D.conj g) (g K g⁻¹) (fun z => (D.conjugator g).toLift.act (π z)) ω
  (fun z => D.conjFunctional g hg (Ω z)) S A`, with the same `ω`, `S` and `A`.

### Jacquet values (namespace `Tempered`)

- `JacquetValue.conj g hU hU' hΛ`: if `hU : Outer.Preserves g U χ`,
  `hU' : Outer.Preserves g⁻¹ U χ` and `hΛ : JacquetValue C χ D τ ω Λ`, then
  `JacquetValue (C.conj g _) χ (D.conj g) ((D.conjugator g).toLift.act τ) ω
  (D.conjFunctional g hU' Λ)`, where the cell is formed with `h` from `Preserves.conj_mem`.

## Proofs

The membership and character facts unfold `Outer.Preserves`. In `Parabolic.conj` and
`Parabolic.conjugator` every field is a statement about membership in a conjugate subgroup and
follows from `mem_conjugateSubgroup`. The evaluation formula `conjSection_eval` holds by
definition: `Conjugator.left` translates by `g` on the left and `D.ind π g` on the right. The
two inverse laws follow from `ind_ind` and the inverse laws of `Conjugator.left`.

For `Continues.conj`, the fields are transported one at a time. The subgroup `g K g⁻¹` is compact
and open, and `x = p k` for `g⁻¹ x g = p' k'` gives `p = g p' g⁻¹`, `k = g k' g⁻¹`. A section `f₀` of
the conjugate parabolic is `conjSection` of `conjSectionInv f₀`, which lies in a flat family for
`K`; its image under `conjSection` is flat for `g K g⁻¹` by `conjSection_eval`. For the
integrals, `conj_integrand` identifies the conjugate integrand composed with `conjEquiv` with the
integrand of `C` at `conjSectionInv f'`. Since `conjEquiv` is a measure-preserving
homeomorphism, integrability and the integral transfer by
`MeasurePreserving.integrable_comp_emb` and `MeasurePreserving.integral_comp`, and the value is
`Ω z (conjSectionInv f') = conjFunctional (Ω z) f'`. For analyticity, a family flat for `g K g⁻¹`
goes under `conjSectionInv` to a family flat for `K` (`conjSectionInv_eval`). The sets `S` and `A`
are unchanged.

`JacquetValue.conj` takes the line, subgroup, functionals and sets of `hΛ`, conjugates the
subgroup, which then contains `g * C.long * g⁻¹`, and applies `Continues.conj`.

## Use and source

In AGIKMS (Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3), Appendix D.2 states the
generic-action premise, and Remark D.2.2 (tex label `appa-o1`) treats the disconnected group
`G = O_{2n}`, with test functions and `u` taken for `G° = SO_{2n}` and the factor
`1/(G : G°)`. For the full orthogonal group the comparison of Whittaker functionals also meets
the conjugation of the inducing data by an element `δ` of `G` outside `G°`. In the Library this
conjugation appears in `Tempered.OuterEquationData`, the inputs of the exceptional equation of
§1.8 used by `Tempered.SignedOuterNormalizationStatement`: a conjugator `ε` from `P` to a
parabolic `Q` with representative `δ`, a second cell `C'` with representative
`δ * C.long * δ⁻¹`, and a Jacquet value for `C'`, `Q` and `ε.toLift.act τ`. The Whittaker
functionals there are the continued Jacquet integrals of §1.8.
When `δ` preserves the Whittaker datum `(U, χ)` and `δ ^ 2 = 1`, `Preserves.inv_of_sq` gives
the hypothesis on `δ⁻¹`, and this module gives the conjugate parabolic, the conjugate cell with
its geometric data in the form of `Tempered.OuterEquationData`, and the transport of the Jacquet
value from `τ` to its conjugate. The construction is elementary group theory and the change of
variables `n ↦ δ n δ⁻¹` in the Jacquet integral; it is derived for this Library and not taken
from a written proof.
