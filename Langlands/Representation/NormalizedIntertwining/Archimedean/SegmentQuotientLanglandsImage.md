# A discrete series segment quotient as a reversal image

The theorem `exists_normalizedValue_isIsomorphicToRange_of_isSegmentQuotient`
combines `LanglandsQuotientImageFor` with the definition of `IsSegmentQuotient`.
It is the identification of the quotient of a decreasing segment in
Mœglin–Waldspurger §I.5 with the image of the normalized reversal in §I.2 (1).
The theorem works for any parameter system with the stated quotient-image
property, including the systems for `GL_n(ℝ)` and `GL_n(ℂ)`.

Let `δ` be an irreducible admissible discrete series block and let `J` realize
`J(δ, x, x + k)`. Write `I` for the standard induction with factors `δ` and
exponents `s_j = x + k − j` for `0 ≤ j ≤ k`. The real parts of `s` are
nonincreasing, so `LanglandsQuotientImageFor` supplies a regular presentation
of the normalized reversal at `s`. For its value `A`, `ker A` is the largest
proper `(𝔤, K)`-submodule of `I`.

The quotient hypothesis gives a surjective intertwiner `q : I → J`. Its target
is irreducible and nonzero. The lemma `eq_ker_of_largest_proper` therefore gives
`ker A = ker q`. In Lean, `liftQ` factors `A` through `I / ker q`, which
`LinearMap.quotKerEquivOfSurjective` identifies with `J`. The resulting linear
map sends `q u` to `A u`. Surjectivity of `q` lets the proof verify both
intertwining identities on vectors `q u`. Equality of kernels gives
injectivity, and the formula gives equality of the two ranges. Together these
properties witness `IsIsomorphicToRange`.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
ÉNS (4) 22 (1989), 605–674, §I.2 (1), printed p. 609, and §I.5, printed
p. 612. `moeglin-waldspurger-1989-residual-spectrum`.
