# Conjugation of trace-class operators by a linear isometric equivalence

The module `Langlands.Analysis.OperatorTraceIsometry` (namespace
`Langlands.Analysis.OperatorIdeals`) proves that the Hilbert–Schmidt and trace-class conditions
and the trace (`IsHilbertSchmidt`, `IsTraceClass`, `operatorTrace`, module
`Langlands.Analysis.OperatorIdeals`) are invariant under conjugation by a linear isometric
equivalence `e : H ≃ₗᵢ[ℂ] J` of complex Hilbert spaces. It is the linear counterpart of the
Library's `Langlands.Analysis.OperatorTraceConjugate`, which treats conjugate-linear isometries,
and follows the same proof.

## Declarations

- `isometryConj e T = e ∘ T ∘ e⁻¹ : J →L[ℂ] J` for `T : H →L[ℂ] H`; `isometryConj_apply`
  (`isometryConj e T (e x) = e (T x)`), `isometryConj_comp` (multiplicativity) and
  `isometryConj_symm` (conjugating back along `e⁻¹` recovers `T`).
- `isometryHilbertBasis e b`: the Hilbert basis `i ↦ e (b i)` of `J` for a Hilbert basis `b` of
  `H` (orthonormality from `Orthonormal.comp_linearIsometryEquiv`; completeness of the family
  because a vector of `H` orthogonal to every `b i` is `0`).
- `isHilbertSchmidt_isometryConj`, `isTraceClass_isometryConj`, `operatorTrace_isometryConj`:
  `isometryConj e T` is Hilbert–Schmidt, resp. trace class, when `T` is, and
  `operatorTrace (isometryConj e T) = operatorTrace T` for trace-class `T`.

## Proofs

Hilbert–Schmidt: `‖isometryConj e T (e (b i))‖ = ‖T (b i)‖`, so the Hilbert–Schmidt sum in the basis
`e ∘ b` is the one of `T` in `b`; basis independence (`hilbertSchmidtBasisIndependence`) transfers
summability to a basis indexed by a subset of `J`, as `IsHilbertSchmidt` requires. Trace class:
factor `T = U V` with `U`, `V` Hilbert–Schmidt (`traceClassFactorization`); then
`isometryConj e T = isometryConj e U ∘ isometryConj e V` is a product of Hilbert–Schmidt operators,
hence trace class (`hilbertSchmidtProductTraceClass`). Trace: compute both traces in the bases
`e ∘ b` and `b` (`operatorTraceBasis`); the terms `⟪e (b i), e (T (b i))⟫ = ⟪b i, T (b i)⟫` agree.
