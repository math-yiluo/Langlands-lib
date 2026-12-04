# Matching cutoff coefficients of a supercuspidal Jacquet–Langlands pair, with their traces

`Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceStatement` adds the
character relation on the matched functions to
`SupercuspidalCoefficientDivisionMatchingStatement`. The module states the proposition and does
not prove it.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero, `D` a finite-dimensional central
division algebra over `F` with its module topology, `n > 0`, `G = GL_n(F)`, `μ` a Haar measure on
`G` and `ν` a Haar measure on `Dˣ`, both for the Borel σ-algebras. Let `π` on `V` and `τ` on `W`
form a local Jacquet–Langlands pair (`IsJacquetLanglandsPair F D n π τ`), with `π`
square-integrable and supercuspidal (`GeneralLinear.IsSupercuspidal`). Then there is a complex
number `a ≠ 0` such that for all `v ∈ V`, smooth linear forms `ℓ` on `V`, `w ∈ W` and smooth
linear forms `k` on `W` with `ℓ(v) = k(w)`, the functions

- `f = BaseChange.SupercuspidalCutoff.cutoff π ℓ hn hπ hℓ v`, the inverse coefficient
  `g ↦ ℓ(π(g⁻¹) v)` cut off to the window `0 ≤ ord det g < n`, and
- `f' = a • DivisionCutoff.cutoff F D τ _ w k`, `a` times the inverse coefficient
  `x ↦ k(τ(x⁻¹) w)` cut off to the corresponding window of the reduced norm,

satisfy

1. `HasVanishingConstantTerms f`;
2. `AreMatching μ ν f f'`;
3. `Character.distribution μ π _ f = (-1)^(n-1) · Character.distribution ν τ _ f'`, that is,
   `tr π(f) = (-1)^(n-1) tr τ(f')`.

Clauses 1 and 2 are the conclusion of `SupercuspidalCoefficientDivisionMatchingStatement`, with
the same rescaling. Clause 3 is the character relation of the pair, read on these two
functions.

## Source

Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples `p`-adiques*, in
Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur un corps local*,
Hermann, 1984, §B.2.a, printed p. 83 (source `bdkv-1984-representations-local-field`, printed
page = PDF page − 4): the correspondence `π ↦ π'` between `GL(n, F)` and `GL(m, D)` is
characterized by `(-1)^m trace π'(φ') = (-1)^n trace π(φ)` whenever the orbital integral of `φ`
is the orbital integral of `φ'` extended by zero. With `m = 1` this is clause 3 for every pair
of matching functions; the statement asks for it on the pair of clauses 1 and 2 only.

## Why the rescaling of the matching gives the relation

The Library's proof of `SupercuspidalCoefficientDivisionMatchingStatement`
(`supercuspidalCoefficientDivisionMatching`) takes `a = M⁻¹ · N · d⁻¹ · (−1)^(n−1)`, where `d` is
the formal degree of `π` for a Haar measure on `G ⧸ Z_G`, `N = dim W`, and `M` is the volume of
`Dˣ ⧸ Z_D` for the compatible measure; both quotient measures come from one Haar measure `η` on
`Fˣ`, carried to the two centres.

An inverse coefficient `g ↦ ℓ(π(g⁻¹) v)` is not invariant under the centre: it transforms by the
inverse of the central character. The integrated operator `π(f)` is computed through the scalar
integrands `g ↦ ℓ(π(g⁻¹) v) · L(π(g) x)` (for linear forms `L`), in which the central scalars of
the inverse coefficient and of the forward action cancel; these integrands descend to the full
central quotient `G ⧸ Z_G` (module `Langlands.BaseChange.SupercuspidalCutoffTraces`). The window
`0 ≤ ord det g < n` meets each fibre of `G → G ⧸ Z_G` in a coset of `O_Fˣ` (scalar matrices), of
`η`-measure `η(O_Fˣ)`; the same holds on `Dˣ` for the reduced-norm window. The orthogonality
relations then give `tr π(f) = η(O_Fˣ) · ℓ(v) / d` (formal degree) and
`tr τ(f') = a · η(O_Fˣ) · M · k(w) / N` (compactness of `Dˣ ⧸ Z_D`), which agree up to the sign
`(−1)^(n−1)` when `ℓ(v) = k(w)`.
