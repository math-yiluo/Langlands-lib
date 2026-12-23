# Proof of Langlands–Shelstad Lemma 2.5.A: `∂ r_p = t_p`

Module `Langlands.Endoscopy.TransferFactor.ChiCochainCoboundaryProof`. It proves
`ChiCochainCoboundaryStatement` of `Langlands.Endoscopy.TransferFactor.ChiCochainCoboundary`.
The theorem is `ChiCochainCoboundary.chiCochainCoboundary`; every lemma of the file is in the
namespace `Langlands.Endoscopy.TransferFactor.ChiCochainCoboundary`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271: Lemma 2.4.A (§2.4) and Lemma 2.5.A with its proof (§2.5, pp. 16–18 of the PDF). The
Lean proof follows LS's two steps, the reduction to one gauge by Lemma 2.4.A and the computation
for the gauge `p₀` of the choices. It works throughout with exponents of signs and their
parities, not with LS's explicit case discussion.

## Notation

`T̂ = Hom(Y, ℂ^×)` is `Multiplicative Y →* ℂˣ`. For `f : W → T̂`, `cobdry q ρY f v w` is the
coboundary `f(v) · v(f(w)) · f(vw)⁻¹`, where `v` acts through `dualAct`. By its definition in
`Langlands.Endoscopy.TransferFactor.ChiEmbedding`, the cochain with gauge `p` is

    chiCochain … p w = gaugeSign ρX pair R p p₀ (q w) · ∏ α ∈ Λ, orbitCochain … α (S α) (v₀ α) (v₁ α) w

with `p₀ = choiceGauge q ρX Λ S`, the gauge that is `1` exactly on the roots `σ_t⁻¹ α`
(`α ∈ Λ`, `t ∈ S α`).

## Auxiliary lemmas

* `T_mul_inv`, `T_prod_inv`, `T_inv_pow`, `T_pow_add`, …: group identities in `T̂`, stated with
  the instances that the statements of the file elaborate to. The generic Mathlib lemmas do not
  rewrite there, because the monoid structures on `ℂˣ` reached through `CommRing ℂ` and through
  `Semiring ℂ` agree only up to unfolding.
* `tensorPoint_*` and `sign_*`: `z ⊗ α` is multiplicative in `z`, `z ⊗ (-α) = z⁻¹ ⊗ α`, and the
  sign `(-1) ⊗ α` is its own inverse and equals `(-1) ⊗ (-α)`.
* `dualAct_tensorPoint`: `w(z ⊗ β) = z ⊗ σ_w β`, from the invariance of the pairing.
  `cobdry_mul` and `cobdry_prod`: the coboundary is multiplicative in the cochain.

## Part I: Lemma 2.4.A (`cobdry_gaugeSign`)

`sgnProd pair R e = ∏_{β ∈ R} ((-1) ⊗ β)^{e(β)}`. `gaugeSign` and `gaugeTwoCocycle` are such
products with `e` the indicator of `signCond` and of `cocycleCond`, conditions on the truth values
of the gauges at `β`, `σ⁻¹β` and `(στ)⁻¹β` (`gaugeSign_eq_sgnProd`,
`gaugeTwoCocycle_eq_sgnProd`). `dualAct_sgnProd` moves the action of `v` into the exponent, as a
substitution `β ↦ σ_v⁻¹ β`.

* `sgnProd_eq_of_parity`: if `R = -R` and `p` is a gauge on `R`, then `sgnProd pair R e` depends
  only on the parities of `e(β) + e(-β)`. The proof pairs `β` with `-β` and uses
  `(-1) ⊗ (-β) = (-1) ⊗ β`.
* `parity_identity`: the parity identity behind Lemma 2.4.A, on six truth values `p(β)`,
  `p(σ⁻¹β)`, `p((στ)⁻¹β)`, `p₀(β)`, `p₀(σ⁻¹β)`, `p₀((στ)⁻¹β)` and their opposites at `-β`. It is
  checked on all `2⁶` cases.

Together they give `cobdry_gaugeSign`: the coboundary of `w ↦ s_{p/p₀}(σ_w)` is
`t_p(σ_v, σ_w) · t_{p₀}(σ_v, σ_w)⁻¹`.

## Part II: the orbit cochains (`cobdry_orbitCochain`, `prod_orbit_signs`)

Fix `α ∈ Λ`, the transversal `S α` of `W_{±α}\W` and the representatives `v₀ ∈ W_{+α}`, `v₁`
of `W_{+α}\W_{±α}`. For `t ∈ S α` and `v ∈ W`, `t v = u_t(v) · t'` with `t' ∈ S α` and
`u_t(v) ∈ W_{±α}` (`cosetRep`, `cosetCocycle`; the sections `Coset` and `Stab` collect their
properties and those of the stabilizers).

* `chiSection_mul`: the section `s(u) = χ_α(v₀ u v_i⁻¹)` of LS (2.5) satisfies, for
  `u, u' ∈ W_{±α}`,
  `s(u u') = s(u) · s(u')^{±1} · ε`, where the exponent is `+1` if `u ∈ W_{+α}` and `-1`
  otherwise, and `ε = -1` exactly when neither `u` nor `u'` lies in `W_{+α}`. The proof is a
  four-case check from the fields of `IsWeilChiDatum` (`chi_one`, `chi_inv`, `chi_conj_fix`,
  `chi_conj_flip`); the sign comes from `χ_α(v²) = -1` for `v` reversing `α`.
* `orbit_dual` and `orbit_mul` rewrite `v(r_α(w))` and `r_α(vw)` as products over `S α`, the
  first after the bijection `t ↦ t'` of `S α`.
* `cobdry_orbitCochain`: hence the coboundary of the orbit cochain `r_α` is
  `∏_{t ∈ S α} ((-1) ⊗ σ_t⁻¹ α)^{[u_t(v) ∉ W_{+α} ∧ u_{t'}(w) ∉ W_{+α}]}`.
* `prod_orbit_signs`: the product of these over `α ∈ Λ` is `t_{p₀}(σ_v, σ_w)`. The map
  `(α, t) ↦ σ_t⁻¹ α` is a bijection from the pairs onto `{β ∈ R | p₀(β)}` (`lam_mem`,
  `lam_inj`), the terms of `t_{p₀}` off this set are trivial, and `cond_iff` matches the two sign
  conditions. `choiceGauge_neg` (with `not_choiceGauge_neg` and `exists_lam`) shows that `p₀` is
  a gauge on `R`.

## The theorem

`chiCochainCoboundary`: first `-α ≠ α` for `α ∈ R`, since `p` is a gauge. By `cobdry_mul` and
`cobdry_prod` the coboundary of `chiCochain … p` is the product of the coboundary of the gauge
sign and those of the orbit cochains. Part I gives `t_p · t_{p₀}⁻¹` for the first, Part II gives
`t_{p₀}` for the product of the others, and the product is `t_p`.

The proof uses no continuity and no property of the Artin map, only the four fields of
`IsWeilChiDatum` and the conditions of `IsChiChoice`.

## The case of a root pairing (section `PairingRoots`)

For a root pairing `P : RootPairing ι ℤ X Y` with `ι` finite, `R = pairingRootFinset P` and
actions with `IsGaloisRootPairing ρX ρY P`, the section derives the hypotheses of the statement
on `R`, the pairing and the gauge:

* `mem_pairingRootFinset`: `β ∈ pairingRootFinset P ↔ ∃ i, P.root i = β`.
* `neg_mem_pairingRootFinset`: `R = -R`, since `-α_i` is the root `α_{s_i(i)}`
  (`P.reflectionPerm i i`).
* `weil_mem_pairingRootFinset`: `R` is stable under every `σ_w`, from the field `root` of
  `IsGaloisRootPairing`. The invariance of the pairing is its field `pairing`.
* `eq_zero_of_mem_cone_of_neg_mem`: a vector `y` of the monoid cone of a `ℤ`-linearly
  independent finite family with `-y` also in the cone is `0`.
* `basePositive_neg_iff`: the gauge `basePositive P b` of a base `b` (LS §2.6) is a gauge on
  `R`. Every coroot or its negative lies in the cone of the simple coroots
  (`RootPairing.Base.coroot_mem_or_neg_mem`); not both, by the previous lemma, since coroots are
  nonzero.

`chiCochainCoboundary_basePositive` is then Lemma 2.5.A in this setting:
`∂ r_p = t_p` for `p = basePositive P b`, the cochain `chiCochain` with the pairing
`P.toLinearMap`.
