# Inputs for the twisted operator on the middle term of the mixed comparison

This module states five facts used in the proof of the inductive step of AGIKMS
Proposition 4.5.2 (Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv 2410.13504), the normalized
operators of `MixedNormalizedStatement` (module `Langlands.Endoscopy.CoTempered.MixedNormalized`).
It does not prove them. The operators are those of the module
`Langlands.Endoscopy.CoTempered.MixedPairTwisted`: `IsPairTwistedValue … P ρP Q ρQ αP hP αQ hQ U`
says that `U` is the twisted normalized operator `R̃_P(θ ∘ w, ·)` on `P × Q` at the exponents
`(0, 0)`, with block actions `αP`, `αQ`, normalized by the pair factors of the reference
blocks `(ρP, ρQ)`.

Throughout, `σ` is a continuous automorphism of `E` over `F` with `σ * σ = 1`, `θ` is the
pinned twist `glTwist σ n hσ`, `ψW` is a `σ`-invariant additive character of `E` with
self-dual Haar measure `ν`, and `c` is a full local Langlands correspondence for `GL` over
`E`. A *row* for a family `Y` of A-parameters is a `MixedOperators.ArthurRow σ hσ ψW c Y`:
the irreducible representation `π_Y` with L-parameter `⊕ Y j` and Arthur's action `θ_A`,
the `θ`-twisted automorphism normalized by Whittaker functionals for `ψW`.

## The setting of the proof

In `MixedNormalizedStatement` the family `X` over `Fin (m + 1)` has a mixed block `X k`
(`MixedOperators.Shape (X k)`: `X k = φ₀ ⊠ S₂` with `φ₀ = hX.base` irreducible tempered of
degree `e = hX.e`) and tempered blocks `X j`, `j ≠ k`. In the notation of AGIKMS:
`hat` is the row `π_{ψ̂'}` of the swapped blocks other than `k`, `low` the row `π_{ψ₀ᴬ}` of
the diagonal restriction `diagonalA (X k)`, `base` the row of `swap φ₀`, and
`Î₀ = Î_{ψ₀}` the normalized induction `base|det|^{-1/2} × base|det|^{1/2}`
(`MixedOperators.pairModel h₃ h₃ h₀ base.rep base.rep (-(1/2)) (1/2)`). The proof of AGIKMS
(§4.5, proof of Proposition 4.5.2) realizes the action on the middle term
`π_{ψ̂'} × Î_{ψ₀}` by `R̃_P(θ ∘ w, π̃_{ψ̂'} ⊠ π̃_{ψ̂₀})`, extended from `π_{ψ̂'} × π_{ψ̂₀}` with
the same normalization, and computes what it induces on the submodule and on the quotient.
The five statements below are the facts this computation rests on.

The statements `MixedMiddleStructureStatement`, `MixedMiddleHolomorphyStatement` and
`MixedPairRenormalizationStatement` carry the hypotheses of `MixedNormalizedStatement` on
`lift`, `ψ`, `μ`, `X`, `k`, `σ`, `ψW` and `c` verbatim.

## `MixedPairArthurStatement`

AGIKMS Theorem 1.9.1 (Arthur, *The endoscopic classification of representations*,
Theorem 2.5.3) for two blocks. Let `P`, `Q`, `R` be rows for families `Y₁`, `Y₂`, `Y`
(over `Fin m₁`, `Fin m₂`, `Fin m`) with `∑ d₁ + ∑ d₂ = ∑ d`, and let
`ι : R ≅ P × Q` (`pairModel h₁ h₂ h P.rep Q.rep 0 0`). Then the operator on `P × Q` with
block actions Arthur's actions `P.action`, `Q.action`, normalized by the pair factors of
`(P, Q)` themselves, has a value at `(0, 0)`, and every such value `U` satisfies
`U (ι x) = ι (R.action x)`.

Mathematically: the normalized operator `R_P(θ(w), π_{ψ₁} ⊠ π_{ψ₂}, ψ)` is holomorphic at
`0`, and AGIKMS Theorem 1.9.1 asserts `R̃_P(θ ∘ w, π̃_{ψ₁} ⊠ π̃_{ψ₂}) = θ_A`: the twisted
normalized operator built from Arthur's actions on the blocks is Arthur's action on
`π_ψ = π_{ψ₁} × π_{ψ₂}`. In the proof of
Proposition 4.5.2 it is used for `π_{ψ̂} = π_{ψ̂'} × π_{ψ̂₀}` and for
`π_{ψ'} ⊕ ψ₀ᴬ = π_{ψ̂'} × π_{ψ₀ᴬ}`. For `(ρP, ρQ) = (P, Q)`, `IsPairTwistedValue` unfolds to
`TwistedGL.IsTwistedValue` on the shape `BlockShape.ofPair`.

## `MixedPairNaturalityStatement`

Naturality of the twisted normalized operators in the second block. Let `P`, `ρP` be
representations of `GL_a(E)` and `Q`, `Q'`, `ρQ` of `GL_b(E)`, with `θ`-twisted
automorphisms `αP` of `P`, `αQ` of `Q` and `αQ'` of `Q'`, and let `f : Q → Q'` be an
intertwining map with `f ∘ αQ = αQ' ∘ f`. If `U` and `U'` are the operators on `P × Q` and
on `P × Q'` with block actions `(αP, αQ)` and `(αP, αQ')`, both normalized by the pair
factors of the same reference blocks `(ρP, ρQ)`, then
`pairMap f (U v) = U' (pairMap f v)` for every `v`, where `pairMap f : P × Q → P × Q'` is
the map of inductions induced by `id_P` and `f` (`MixedOperators.pairMap`).

Mathematically: the unnormalized operators `M(w, ·, s)` commute with the maps of
inductions induced by maps of the inducing representations, by their integral formula in
the domain of convergence and then by rationality in `q^{-s}`; the pullback `θ*` and the
maps induced by the block actions commute with `pairMap f` by `f ∘ αQ = αQ' ∘ f`; and both
operators are divided by the same scalar factor `r(w, ρ, s)`. This is the sense in which
AGIKMS say that the operator on `π_{ψ̂'} × Î_{ψ₀}` *induces* operators on the submodule and
on the quotient.

## `MixedMiddleStructureStatement`

The structure of `Î_{ψ₀}`. In the setting of `MixedNormalizedStatement`, given the
extension `ext` of `tgt` by `sub` with middle term `hat × Î₀`, whose inclusion is
`pairMap j₀ ∘ ι` for an intertwining map `j₀ : low → Î₀`, there are a row `tgt₀` for the
family with the single member `swapRep (X k)` and a nonsplit extension
`ext₀ : low → Î₀ → tgt₀` (`MixedTransition.Extension`) whose inclusion is `j₀`.

Mathematically: `Î_{ψ₀} = π_{φ₀}|·|^{-1/2} × π_{φ₀}|·|^{1/2}` (for the row `base` of
`swap φ₀`) is a product of two linked segments and has length two (Zelevinsky,
*Induced representations of reductive p-adic groups II*), with unique irreducible subrepresentation
`π_{ψ₀ᴬ}` and unique irreducible quotient `π_{ψ̂₀}` (AGIKMS, proof of Proposition 4.5.2:
`Î_{ψ₀} = π_{ψ₀ᴬ} + π_{ψ̂₀}` in the Grothendieck group). The extension `ext` forces
`j₀ ≠ 0`, so `j₀` is the inclusion of the unique irreducible subrepresentation, its
cokernel is irreducible and nonsplit, and the comparison of L-parameters through
`tgt ≅ hat × coker j₀` identifies the cokernel with the row of `swapRep (X k)`.

## `MixedMiddleHolomorphyStatement`

Holomorphy on the middle term. In the setting of `MixedNormalizedStatement`, for rows
`hat`, `tgt₀` (of `swapRep (X k)`) and `base`, and any `θ`-twisted linear automorphism `β`
of `Î₀`, the operator on `hat × Î₀` with block actions `hat.action` and `β`, normalized by
the pair factors of the reference blocks `(hat, tgt₀)`, has a value at `(0, 0)`.

Mathematically (AGIKMS, proof of Proposition 4.5.2): the family
`r(w, π_{ψ̂'} ⊠ π_{ψ̂₀}, s)⁻¹ M(w, π_{ψ̂'}|·|^{s'} × Î_{ψ₀}|·|^{s})` decomposes as the
composition of the normalized operators
`π_{ψ̂'} × π_{φ₀}|·|^{s-1/2} × π_{φ₀}|·|^{s+1/2} → π_{φ₀}|·|^{s-1/2} × π_{ψ̂'} × π_{φ₀}|·|^{s+1/2}
→ π_{φ₀}|·|^{s-1/2} × π_{φ₀}|·|^{s+1/2} × π_{ψ̂'}`, up to a scalar meromorphic function
holomorphic at `(0, 0)` (AGIKMS Lemma 1.7.3), and the two factors are holomorphic at
`(0, 0)` by Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, I.6.3, Lemma (ii). The
block action `β` does not enter the holomorphy; it enters `U` only through the map
induced by the block equivalences.

## `MixedPairRenormalizationStatement`

The change of normalization on the submodule. In the setting of `MixedNormalizedStatement`,
let `c₀` be the value at `0` of the holomorphic extension of
`normalizer(diagonalA (X k)) / normalizer(swapRep (X k))`, the ratio of the factors `b` and
`a` of `MixedNormalizedStatement`. If `U` is the operator on `hat × low` with block actions
`hat.action`, `low.action`, normalized by the pair factors of `(hat, low)`, then the operator
with the same block actions normalized by the pair factors of `(hat, tgt₀)` has a value `U'`
at `(0, 0)` with `U' v = c₀ • U v` for every `v`.

Mathematically (AGIKMS, proof of Proposition 4.5.2): the operator on
`π_{ψ̂'} × Î_{ψ₀}` induces on `π_{ψ̂'} × π_{ψ₀ᴬ}` the operator
`R̃_P(θ ∘ w, π̃_{ψ̂'} ⊠ π̃_{ψ₀ᴬ})` times
`γ_A(s, ψ̂' ⊗ ᶜψ̂₀, ψ_E) / γ_A(s, ψ̂' ⊗ ᶜψ₀ᴬ, ψ_E)` at `s = 0`: the two normalizing factors
`r(w, ·, s)` differ by this ratio of Arthur's γ-factors, by the compatibility of the local
Langlands correspondence with Rankin–Selberg factors. The ratio is the limit of
`normalizer(diagonalA (X k)) / normalizer(swapRep (X k))`, since
`MixedSign.normalizer lift ψ μ X k A` is the inverse of the product over `j ≠ k` of the
γ-factors `MixedCross.gamma ψ μ (swapRep (X j)) (MixedCross.conjRep lift A)`.
