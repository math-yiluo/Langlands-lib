# Existence of the archimedean segment quotients `J(δ, a, a + k)`

`segmentQuotientExistence` proves `SegmentQuotientExistenceStatement` (module
`GenericSegmentInputs`). [Target statement](GenericSegmentInputs.md)

For `F = ℝ` and `F = ℂ` with their parameter systems, take an irreducible admissible discrete
series block `δ` of `GL_d(F)` with `d > 0`, and let `k ∈ ℕ` and `a ∈ ℝ`. Then some block `J` of
`GL_{(k+1)d}(F)` satisfies `IsSegmentQuotient J δ k hd rfl a`. Its `(𝔤, K)`-module is
irreducible and admissible and is the image of a surjective map of `(𝔤, K)`-modules from
`δ[a + k] × δ[a + k − 1] × ⋯ × δ[a]`. Mathematically `J` is the representation
`J(δ, a, a + k)` of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), §I.2 and §I.5. It is the Langlands quotient of this standard module.

The theorem is the pair of its two halves:

- `realSegmentQuotientExistence` (module `RealSegmentQuotient`). The block induction is
  identified with a real standard module in Langlands order. Its Langlands quotient
  (`realLeviLanglandsQuotient`) is irreducible and admissible. It has a smooth Hilbert
  globalization (`realHilbertGlobalization`), so it is isomorphic to a block of matrix
  coefficients (module `CoefficientBlock`).
  [Real case](RealSegmentQuotient.md), [Coefficient blocks](CoefficientBlock.md)
- `complexSegmentQuotientExistence` (module `ComplexSegmentQuotient`). Here `d = 1` and `δ` is a
  unitary character `χ`. The block of `g ↦ χ(det g) |det g|_ℂ^{a + k/2}` is one-dimensional,
  hence irreducible and admissible. Pairing the standard module against the inverse character
  with `complexStandardDuality` gives a surjective intertwiner onto it.
  [Complex case](ComplexSegmentQuotient.md)
