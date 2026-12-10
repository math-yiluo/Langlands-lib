# Part (a″): the character formula of a limit of discrete series, read on the ρ-cover

`LimitOfDiscreteSeriesCartanNumeratorStatement R`, part (a″) of the statement S14.5 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md)
(stated in `DiscreteSeriesCartanCharacterReductionStatement`), says: let `R` have connected real
points (so `R` is of inner type and `R₀ = R.zeroReductive hR` is the real reductive structure on
`⁰G`), `𝔥` be a θ-stable Cartan subalgebra of split rank `0` with a positive system `P`, `⁰G` be
connected, and `δ` be a discrete series or a nondegenerate limit of discrete series of `G`
modulo `A_G`, with `A_G` acting by `χ⁻¹`. If the restriction of `δ` to the identity component of
`⁰G` is the limit `π(λ₀, Δ⁺)` of data `(𝔱, λ₀, Δ⁺)` (`IsLimitOfDiscreteSeries`) with `𝔱 ⊆ 𝔥`,
and `Δ⁺` is the restriction to `𝔱` of a positive system `P₀` of `𝔥`, then every regular
character function `Θ` of `δ` satisfies `Δ Θ = (−1)^q ε_I(P₀, P) Σ_w ε_I(w) (w · η)` on the
regular points of the ρ-cover `B̃` of `P`, for a genuine character `η` of `B̃` whose differential
restricts to `λ₀` on `𝔱` (`HasSignedCartanNumerator`), with `q = ½ dim(⁰G/K)`.

This module states the three inputs and their reduction.

## The formula with an explicit positive system

`RealReductiveGroup.IsCompactCartanCharacterFormula R 𝔥 λ Δ Θ` is the text of
`IsDiscreteSeriesCharacterFormula R 𝔥 λ Θ` with the positive system `positiveRootsOfForm 𝔥 λ`
of the regular form `λ` replaced by an arbitrary set `Δ` of forms. Writing `B` for the compact
Cartan subgroup `R.compactCartanSubgroup 𝔥` (the centralizer of `𝔥` in the identity component
of `G`) and `W = R.compactWeylGroup 𝔥`, it asks for characters `ξ_w` (`w ∈ W`) of `B`, numbers
`d(w)` and characters `ζ_α` of `B` such that

- each `ξ_w` is continuous with differential `n · λ − ρ_Δ`, and `d(w) = det(Ad(n)|_𝔥)`, for
  every representative `n` of `w` in the normalizer of `B` in `G⁰` with `Ad(n)𝔥 = 𝔥`;
- for `α ∈ Δ`, `B` acts by `ζ_α` on the complex root space of `−α`;
- on every regular `g ∈ ⁰G` lying in `B`,
  `Θ(g) ∏_{α∈Δ} (1 − ζ_α(g)) = (−1)^q Σ_{w∈W} d(w) ξ_w(g)`, with
  `q = (dim 𝔭 − dim 𝔞_G)/2`.

This is the formula `Θ = (−1)^q Σ_{w} ε(w) e^{wλ} / ∏_{α∈Δ} (e^{α/2} − e^{−α/2})` of Knapp 1986,
Theorem 12.7 (printed p. 436), multiplied by the denominator and by `e^{−ρ_Δ}`. For a regular
`λ` and `Δ = positiveRootsOfForm 𝔥 λ` it is `IsDiscreteSeriesCharacterFormula`; the theorem
`RealReductiveGroup.isDiscreteSeriesCharacterFormula_iff` records this (`Iff.rfl`).

## The three statements

- `LimitOfDiscreteSeriesCompactCartanCharacterStatement R`: let `G` be connected, `𝔱` a compact
  Cartan subalgebra and `δ` the limit of discrete series of data `(𝔱, λ, Δ)`
  (`IsLimitOfDiscreteSeries`: its Harish-Chandra module is Zuckerman's tensoring functor applied
  to a discrete series of regular parameter `λ + μ` and a finite-dimensional representation of
  lowest weight `−μ`). Then every regular character function `Θ` of `δ`, for a Haar measure on
  `⁰G` and a character `χ` of `A_G`, satisfies `IsCompactCartanCharacterFormula 𝔱 λ Δ Θ`. This
  is the character formula of the limits on the compact Cartan subgroup (Knapp 1986, §XII.7,
  Theorem 12.26 and the proof of its part (a), printed pp. 460–466): the compact-Cartan
  numerator of the discrete series `π_{λ+μ}` (Theorem 12.7 (a), printed p. 436), with the
  parameter moved from `λ + μ` to `λ` by the tensoring functor (Proposition 10.44 (b),
  eq. (10.77), printed pp. 379–381). Knapp writes the resulting alternating sum
  `τ_B = (−1)^q Σ_{w ∈ W_K} (det w) ξ_{wλ}` on printed p. 466 (in the proof of part (b′)); the
  descent through the centre uses the integrality of `λ + ρ_Δ` (Remark (2), printed p. 461).
  The patching result Theorem 12.6 (printed p. 432, with equations (12.17) and (12.18) of its
  proof on printed p. 435), which the proof of (a) applies to the numerators on the other
  Cartan subgroups, is not needed for the compact Cartan subgroup. The statement
  makes no nondegeneracy assumption: if `⟨λ, α⟩ = 0` for a compact simple root `α` of `Δ`, the
  limit is `0` (Knapp 1986, Theorem 12.26 (b)), and the right side vanishes too, since the
  reflection in `α` lies in `W`, fixes `λ` and has determinant `−1` (the pairing of `w` with
  `w s_α` on printed p. 466). The measure on `⁰G` is required to be a Haar measure.
- `IdentityComponentRegularCharacterTransferStatement R`: let `R` have connected real points,
  `⁰G` be connected, `μ` a Haar measure on `⁰G`, `A_G` act on `δ` by `χ⁻¹` for a continuous `χ`,
  and `Θ` a regular character function of `δ`. Then `Θ`, read on the group `⁰G'` of the identity
  component `G' = (⁰G)⁰` (with its real reductive structure `R₀.identityComponent`), is a regular
  character function of the restriction of `δ` to `G'`, for some Haar measure on `⁰G'` and some
  character of the split component of `G'`. This is the passage from `G` to `⁰G` (test
  functions on `⁰G` extended along `G = ⁰G × A_G`, the trace of `δ(f)` computed through the
  scalar action of `A_G`) followed by the passage from `⁰G` to its identity component.
- `LimitOfDiscreteSeriesNumeratorTranscriptionStatement R`: under the hypotheses of part (a″)
  with `⁰G` connected, let `𝔱 ⊆ 𝔥` be a compact Cartan subalgebra of the Lie algebra of `G'`,
  `Δ` a positive system of the roots of `𝔱` that is the restriction to `𝔱` of a positive system
  `P₀` of `𝔥`, and `Θ` a function on `⁰G` that satisfies
  `IsCompactCartanCharacterFormula 𝔱 λ₀ Δ` when read on `⁰G'`. Then there is `λ` on `𝔥`
  restricting to `λ₀` on `𝔱` with `HasSignedCartanNumerator 𝔥 P₀ P Θ λ`. This is the
  transcription of the formula to the ρ-cover `B̃` of `P`: for connected `⁰G` the compact
  Cartan subgroup of `𝔱` in `G'` is the Cartan subgroup `B` of `𝔥` in `⁰G` (because
  `𝔥 = 𝔱 ⊕ 𝔞_G` and `𝔞_G` is central), and the two Weyl groups agree. Identify the roots of
  `𝔥` with their restrictions to `𝔱`, so that `ζ_α`, the character of `B` on the root space of
  `−α`, is `ξ_α⁻¹`, and put `u(h) = ∏_{β∈P₀∖P} ζ_β(h)⁻¹`. The roots of `P` are those of
  `P₀ ∩ P` and the `−β` with `β ∈ P₀∖P`, and `1 − ξ_{−β}⁻¹ = 1 − ζ_β⁻¹ = −ζ_β⁻¹ (1 − ζ_β)`, so
  the Weyl denominator of `P` at `(h, z) ∈ B̃` is
  `D_P(h, z) = (−1)^{|P₀∖P|} z u(h) ∏_{α∈P₀} (1 − ζ_α(h))`. One takes
  `η(h, z) = z u(h) ξ_1(h)`: `z`, `u` and `ξ_1` have differentials `ρ_P`, `ρ_{P₀} − ρ_P` and
  `λ₀ − ρ_Δ` on `𝔱`, so the differential of `η` restricts to `λ₀`. The Weyl translates of `η`
  match the characters `z u ξ_w` because two continuous characters of the connected compact
  torus `B` with the same differential agree, and `det(Ad(n)|_𝔥) = ε_I(P, n · P)`.

## The reduction

`LimitOfDiscreteSeriesCartanNumeratorReductionStatement R` says: if
`LimitOfDiscreteSeriesCompactCartanCharacterStatement` holds for `R₀.identityComponent` whenever
`R` has connected real points, and the transfer and the transcription statements hold for `R`,
then `LimitOfDiscreteSeriesCartanNumeratorStatement R` holds. The identity component of `⁰G` is
connected, so the formula of the limit holds there for the restricted character function given
by the transfer; the transcription turns it into the signed numerator.

## Groups of split rank at most one

`LimitOfDiscreteSeriesCartanNumeratorRankOneStatement R` is part (a″) for the groups whose
θ-stable Cartan subalgebras all have split rank at most one (`HasSplitRankAtMostOne`).
`LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement R` asks the formula of the limits
only for `R₀.identityComponent` when `R` has split rank at most one, and
`LimitOfDiscreteSeriesCartanNumeratorRankOneReductionStatement R` is the corresponding
reduction.

## Sources

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: §XII.7, Theorem 12.26 and its proof, printed pp. 460–466
  (the proof of part (a) on printed p. 462, Remark (2) on printed p. 461, the compact numerator
  of the limit on printed p. 466); Theorem 12.7 (a), printed p. 436; Proposition 10.44 (b),
  eq. (10.77), printed pp. 379–381; Theorem 12.6, printed p. 432, with equations (12.17) and
  (12.18) on printed p. 435.
