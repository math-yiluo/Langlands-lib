# The limit of the normalizing product at an exceptional point

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalNormalizingLimit` proves
`kpWeil_tendsto_normalizingProduct`. On the cover of `GL_r(𝔸_K)` built from the Hilbert symbol of
Kazhdan and Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), assume the
coefficient compatibility `hcoeff`. At every place `v`, the coefficient map `ρ v` sends
`typeASteinbergDefect α a b` to `(WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹`
for every root `α` of the auxiliary Steinberg group and all nonzero elements `a, b` of
the completion field. Let `ω` be exceptional (`IsKPAdelicExceptionalCharacter`), with root
characters `χ i j` (`IsKPRootPowerHeckeCharacter`, `i < j`) and completed L-functions
`Λ i j` (`HeckeCharacter.IsCompletedLFunction`). Then there is a real number `a > 0` such that

    ∏_{i<j} Λ i j (1 + n(ν_i - ν_j))  ⟶  a

as `ν → 0` in `ℂʳ` through the points where every `Λ i j` is analytic at `1 + n(ν_i - ν_j)`. This
is the constant `a` of the third assertion of Theorem II.2.3 of Kazhdan and Patterson (§II.2,
p. 121), up to the factor `π^{r₂ r(r-1)/2}` of their normalization of the L-functions: they give
`a = Z_k(2)^{r-1} Z_k(3)^{r-2} ⋯ Z_k(r)`.

## Proof

For `i < j`, the root character `χ i j` is `‖·‖^{j-i}` (`kpWeil_onIdeles_eq_full_pow`, module
`Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacterPowers`). So
`HeckeCharacter.IsCompletedLFunction.exists_pos_eq_of_eq_full_pow` (module
`Langlands.Global.Factors.HeckeCompletedLFunctionNormPower`) gives a function `G i j`, holomorphic
at `1`, with `G i j 1 = b i j > 0` and `Λ i j = G i j` near `1` wherever `Λ i j` is holomorphic.
Set `a = ∏_{i<j} b i j`. As `ν → 0`, every argument `1 + n(ν_i - ν_j)` tends to `1`, so
`∏_{i<j} G i j (1 + n(ν_i - ν_j))` tends to `a`. Near `0`, at the points of the filter, every factor
`Λ i j (1 + n(ν_i - ν_j))` equals `G i j (1 + n(ν_i - ν_j))`, so the two products agree.

## Sources

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. §II.2, printed p. 121
(PDF p. 88): Theorem II.2.3 and the value of `a` in its proof.
