# Proof of LS §2.5: the χ-data cochain changes by a coboundary when the choices change

Module `Langlands.Endoscopy.TransferFactor.ChiChoiceChangeProof`. It proves
`ChiChoiceChangeStatement` of `Langlands.Endoscopy.TransferFactor.ChiChoiceChange`. The theorem
is `ChiChoiceChange.chiChoiceChange : ChiChoiceChangeStatement.{u, v, w, x, y}`; every
declaration of the file is in the namespace `Langlands.Endoscopy.TransferFactor.ChiChoiceChange`.
The file imports `Langlands.Endoscopy.TransferFactor.ChiCochainCoboundaryProof` and reuses its
lemmas on transversals, sections, signs and `T̂`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271, §2.5: the paragraphs after the proof of Lemma 2.5.A ("It remains to check that the
various choices made have no effect on `r_q`, up to 1-coboundaries", p. 18 of the PDF). The
Lean proof follows LS's comparison of the choices, but it writes down the 1-cochain `h` with
`r'_p(w) = h · r_p(w) · (w h)⁻¹` for each change. It does not use Shapiro's lemma or the
vanishing of `H¹(Gal(F₊/F_±), ℂ^× ⊗ X)`. Where it departs from LS is explained below under
"The three changes of choice".

## Notation

`T̂ = Hom(Y, ℂ^×)` is `Multiplicative Y →* ℂˣ`, and `w ∈ W` acts on it by `dualAct q ρY w`.
`IsCohom q ρY r r'` says that `r'(w) = h · r(w) · (w h)⁻¹` for some `h ∈ T̂` and all `w`; this is
the conclusion of `ChiChoiceChangeStatement`. For `α ∈ R` write `W_{+α}`
(`plusStabilizer`) and `W_{±α}` (`pmStabilizer`) for the stabilizers of `α` and of `{±α}`, and
`s = chiSection … α v₀ v₁` for the section `s(u) = χ_α(v₀(u))` of LS (2.5). For `t` in a
transversal `S` of `W_{±α} \ W`, `λ_t = σ_t⁻¹ α`, and `t w = u_t(w) t₂` with `t₂ ∈ S`,
`u_t(w) ∈ W_{±α}` (`cosetRep`, `cosetCocycle`; LS write `w_i w = u_i(w) w_{i'}`). By
definition

    chiCochain … p Λ S v₀ v₁ w = gaugeSign … p p₀ (q w) · ∏ α ∈ Λ, orbitCochain … α (S α) (v₀ α) (v₁ α) w,
    orbitCochain … α S v₀ v₁ w = ∏ t ∈ S, s(u_t(w)) ⊗ λ_t,

where `p₀ = choiceGauge q ρ Λ S` is `1` exactly on the `λ_t`.

## Structure of the proof

The proof passes from `(Λ, S, v₀, v₁)` to `(Λ', S', v₀', v₁')` through an intermediate choice
`(Λ', S', v₀'', v₁'')`, and composes the two coboundaries (`IsCohom.trans`).

1. **Change of `Λ` and `S`** (`chiCochain_change`). For each `α' ∈ Λ'` choose `A(α') ∈ Λ` and
   `g = G(α') ∈ W` with `α' = σ_g A(α')` or `α' = -σ_g A(α')` (the field `orbit` of
   `IsChiChoice`), and put `v₀''(α') = g v₀(A α') g⁻¹`, `v₁''(α') = g v₁(A α') g⁻¹`. This is an
   admissible choice with `Λ'` and `S'` (`mem_plus_conj`, `transversal_conj`), and its cochain is
   cohomologous to the old one.
2. **Change of `v₀, v₁`** (`chiCochain_vchange`), with `Λ'` and `S'` fixed, from `v₀'', v₁''` to
   `v₀', v₁'`.

`chiChoiceChange` specializes to `R = pairingRootFinset P`, `pair = P.toLinearMap` and
`p = basePositive P b`, with the hypotheses supplied by `IsGaloisRootPairing.pairing`,
`weil_mem_pairingRootFinset`, `neg_mem_pairingRootFinset` and `basePositive_neg_iff`. The
condition `-α ≠ α` on `R` follows from `basePositive_neg_iff`, since `-α = α` would give
`p(α) ↔ ¬p(α)`.

## The three changes of choice

### Change of `v₀, v₁` (LS: "Consider a change in `v₀, v₁`")

LS reduce to `R = {±λ}` by Shapiro's lemma, observe that `r_p` and `r_{p'}` agree on `W₊`, and
conclude because `H¹(Gal(F₊/F_±), ℂ^× ⊗ X)` is trivial. The Lean proof writes down the
trivializing element instead. `chiSection_vchange`: the new section agrees with the old one on
`W_{+α}`, and on `W_{±α} \ W_{+α}` it is the old one times the constant
`c = χ_α(v₀' v₀⁻¹) χ_α(v₁ v₁'⁻¹)`. Choose `d ∈ ℂ^×` with `d² = c` (`IsAlgClosed.isSquare`). Then
`orbitCochain_vchange` shows that the orbit cochain changes by the coboundary of
`h_α = ∏_{t ∈ S α} d ⊗ λ_t`: by `dualAct_orbitProd`, `w h_α = ∏_t d^{±1} ⊗ λ_t`, where the sign
is `+` exactly when `u_t(w) ∈ W_{+α}`. So `h_α · (w h_α)⁻¹` is `1 ⊗ λ_t` where `u_t(w) ∈ W_{+α}`
and `d² ⊗ λ_t = c ⊗ λ_t` otherwise. The gauge `p₀` depends only on `Λ` and `S`, so the factor
`gaugeSign` does not change, and `chiCochain_vchange` takes the product over `Λ` (`prod_cohom`).

### Change of `Λ` (LS: "replacing `λ` by `-λ` … If we replace `λ` by `λ' = ϱλ` …")

LS take `w'_i = v w_i` and `v'₀ = v v₀ v⁻¹` for a lift `v` of `ϱ`, and use
`χ_{λ'}(v x v⁻¹) = χ_λ(x)`. The Lean proof makes the same conjugation: `v₀''`, `v₁''` above,
and `chiSection_conj` (via `chi_conj_pm`) gives
`s_{α'}(g y g⁻¹) = s_α(y)` if `α' = σ_g α` and `s_α(y)⁻¹` if `α' = -σ_g α`, using
`χ_{-α} = χ_α⁻¹` for the second case. With `lam_conj`, `tensorPoint_conj` gives
`s_{α'}(g y g⁻¹) ⊗ σ_{g x}⁻¹ α' = s_α(y) ⊗ σ_x⁻¹ α` in both cases. So the replacement of `λ` by
`-λ` and by `ϱλ` are treated together. The new `Λ'` is matched with `Λ` by `A`, a bijection
`Λ' → Λ` by the uniqueness in `IsChiChoice.orbit`; `prod_reindex` reindexes products over `Λ`
by `Λ'`.

### Change of `S` (LS: "Another choice `w'_1, …, w'_n` for `w_1, …, w_n`")

The new transversal `S' α'` need not be `g · S α`, so the Lean proof handles the change of `S`
together with the change of `Λ`. For `t ∈ S α` let `t' ∈ S' α'` represent `W_{±α'} g t`. The
twist `b_t = g⁻¹ t' t⁻¹` (`twist`) lies in `W_{±α}` (`twist_mem`), and `t ↦ t'` is a bijection
`S α → S' α'` (`cosetRep_conj`, `cosetRep_conj'`). By `cosetCocycle_conj`, the element `u'`
of the new orbit is `g b_t u_t(w) b_{t₂}⁻¹ g⁻¹`, so `orbitCochain_transport` gives

    orbitCochain … α' (S' α') (g v₀ g⁻¹) (g v₁ g⁻¹) w = ∏_{t ∈ S α} s(b_t u_t(w) b_{t₂}⁻¹) ⊗ σ_{b_t t}⁻¹ α.

Then `σ_{b_t t}⁻¹ α = ±λ_t` (`tensorPoint_twist`). Write `ε(z) = 1` for `z ∈ W_{+α}` and
`ε(z) = -1` otherwise, and `s^±(z) = s(z)^{ε(z)}` (`signedSection`). For `x, y, z ∈ W_{±α}`,
`chiSection_factor` gives

    s(x y z⁻¹)^{ε(x)} = s^±(x) · s(y) · (s^±(z)^{ε(y)})⁻¹ · (-1)^{factorExp x y z},

from the product rule `s(u u') = s(u) · s(u')^{ε(u)} · (-1)^{[ε(u) = ε(u') = -1]}`
(`chiSection_mul`) and `s(z⁻¹) = -s(z)` on
`W_{±α} \ W_{+α}` (`chiSection_inv`), by cases on `ε(x), ε(y), ε(z)`. With
`dualAct_orbitProd`, `orbitCochain_change` obtains

    O'_{α'}(w) = h₁ · O_α(w) · (w h₁)⁻¹ · ∏_{t ∈ S α} (-1)^{factorExp(b_t, u_t(w), b_{t₂})} ⊗ λ_t,
    h₁ = ∏_{t ∈ S α} s^±(b_t) ⊗ λ_t.

The change of `S` and `Λ` also changes the gauge from `p₀` to `p₀' = choiceGauge q ρ Λ' S'`. LS
reduce to `R = {±λ}`, where `p₀' = ±p₀` and `s_{p₀'/p₀}` is trivial. The Lean proof instead
writes `gaugeSign … p p₂ (q w)` for any gauge `p₂`, orbit by orbit over the old choices:
`sgnProd_orbit` and `gaugeSign_orbit`, through `sgnProd_eq_of_parity` and the bijection
`(α, t) ↦ λ_t` onto the roots with `p₀ = 1`. The factor for `α` is `orbitGauge … p p₂ α (S α) w`,
a product of signs `(-1)^{e(λ_t) + e(-λ_t)} ⊗ λ_t` (`gaugeExp`). Then `orbit_signs_change`
shows that the gauge factor for `p₀'` times the signs `(-1)^{factorExp}` is the gauge factor for
`p₀` times the coboundary of

    h₂ = ∏_{t ∈ S α} (-1)^{F(t)} ⊗ λ_t,   F(t) = [p(λ_t) ∧ b_t ∉ W_{+α}] if α' = σ_g α,
                                          F(t) = [p(λ_t) ∨ b_t ∉ W_{+α}] otherwise

(`twistSignExp`). Its proof compares the exponents modulo 2 at each `t`. It uses
`p₀'(λ_t) ↔ (α' = σ_g α ↔ b_t ∈ W_{+α})` (`choiceGauge_lam'`), `p₀(λ_t)`, `¬p₀(-λ_t)`, the
values of the gauges at `σ_w⁻¹ λ_t = ±λ_{t₂}` (`act_inv_lam`, `gauge_ite`), and
`p(-β) ↔ ¬p(β)`. The parity identity `parity_change` that remains is in sixteen propositions;
after the relations between them are substituted, it is decided by cases on the six free truth
values.

`orbit_cohom` combines `orbitCochain_change` and `orbit_signs_change`: for each `α' ∈ Λ'`, with
`α = A(α')`, the factor `orbitGauge(p₀') · O'_{α'}` is cohomologous to `orbitGauge(p₀) · O_α`,
with `h = h₁ · h₂`. `chiCochain_change` writes both cochains as products over `Λ'` of these
factors (`gaugeSign_orbitGauge`, `prod_reindex`) and multiplies the coboundaries
(`IsCohom.prod`).

## Lemmas of the file, by section

* `Cohom`: `IsCohom`, `IsCohom.trans`, `prod_cohom`.
* `VChange`: `chiSection_one`, `chiSection_vchange`, `dualAct_orbitProd`, `orbitCochain_vchange`,
  `chiCochain_vchange`.
* `Conj`: conjugation by `g` with `α' = ±σ_g α`: `mem_plus_conj`, `mem_pm_conj`, `orbit_symm`,
  `orbit_comp`, `chi_conj_pm`, `lam_conj`, `transversal_conj_gen`, `transversal_conj`,
  `chiSection_conj`, `tensorPoint_conj`, and the group identities `conj_inv_conj`,
  `inv_apply_eq_iff`, `act_conj`.
* `Transport`: `twist`, `twist_mem`, `cosetRep_conj`, `cosetRep_conj'`, `cosetRep_conj_mul`,
  `cosetCocycle_conj`, `conj_twist`; `TransportOrbit`: `orbitCochain_transport`.
* `Twist`: `factorExp`, `signedSection`, `chiSection_inv`, `mul_inv_mem_plus_iff`,
  `chiSection_factor`, `tensorPoint_pow_left`, `tensorPoint_twist`, `orbitCochain_change`.
* `Signs`: `parity_change`, `neg_one_pow_congr`, `neg_one_pow_inv`, `gauge_ite`, `lam_twist`,
  `act_inv_lam`, `prod_reindex`, `gaugeExp`, `twistSignExp`, `choiceGauge_lam'`,
  `sgnProd_orbit`, `gaugeSign_orbit`, `orbit_signs_change`.
* `Assembly`: `comm_aux` (an identity in a commutative group), `orbitGauge`, `IsCohom.prod`,
  `IsCohom.of_eq`, `gaugeSign_orbitGauge`, `orbit_cohom`, `chiCochain_change`,
  `chiChoiceChange`.

The proof uses no continuity of `χ` and no Artin map. Its axioms are `propext`,
`Classical.choice` and `Quot.sound`.
