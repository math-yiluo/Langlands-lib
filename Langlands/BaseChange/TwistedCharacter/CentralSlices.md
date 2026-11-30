# Central translates and fibre slices of twisted traces

Module `Langlands.BaseChange.TwistedCharacter.CentralSlices`, namespace `Langlands.BaseChange`.
Helper results for `Langlands.TraceFormula.sigmaEllipticTwistedTraceCentralCharacterReduction`,
stated for an arbitrary locally compact, totally disconnected Hausdorff group `G`.

## Slices along a locally constant function

For a locally constant `d : G → ℤ`:

- `fibreIndicator d hd k` is the indicator `1_{d = k}` as a `LocallyConstant G ℂ`.
- `sliceTest d hd k f` is the test function `1_{d = k} · f`, defined as
  `Distribution.multiplyTest (fibreIndicator d hd k) f`. `sliceTest_apply` computes it pointwise.
- `exists_finset_sliceTest`: there is a finite `s ⊂ ℤ` such that every slice outside `s` is zero and
  `f = ∑_{k ∈ s} sliceTest d hd k f`. The proof takes for `s` the image under `d` of the support of `f`.
  This image is finite because the support is compact (`Hecke.TestFunction.isCompact_support`) and
  `d` is continuous into the discrete space `ℤ`.
- `apply_eq_sum_sliceTest`: a linear functional `Θ` on test functions satisfies
  `Θ f = ∑_{k ∈ s} Θ (sliceTest d hd k f)` for any such `s`.
- `multiplyTest_sliceTest`, `apply_multiplyTest_eq_sum_slice`: let `c` be a locally constant
  function with `c g = a (d g)`. Multiplication by `c` acts on the slice `k` as the scalar `a k`, so
  `Θ (c · f) = ∑_{k ∈ s} a k · Θ (sliceTest d hd k f)`.
- `sliceTest_leftTranslate`: suppose `d (z⁻¹ x) = d x - e` for all `x`. Then the slice `k` of the
  left translate `x ↦ f (z⁻¹ x)` (`Hecke.TestFunction.leftTranslate z f`) is the translate of the
  slice `k - e` of `f`. The proof is a pointwise computation.

## Twisted traces of translates

Here `ρ` is admissible, `A` is a linear endomorphism of its space, `μ` is a left-invariant measure
that is finite on compacts, and the twisted trace is the Library's `twistedDistribution μ ρ hρ A`.

- `twistedDistribution_eq_of_integratedAction_eq`: the twisted trace depends on a test function only
  through its integrated operator `Hecke.integratedAction`. It is the finite-rank trace of that
  operator composed with `A`.
- `twistedDistribution_leftTranslate_of_smul`: if `ρ z` is the scalar `c`, the left translate of `f`
  by `z` has twisted trace `c · tr (ρ(f) ∘ A)`. The proof rewrites the integrated operator of the
  translate as `ρ z ∘ ρ(f)` (`Hecke.integratedAction_leftTranslate`). With `ρ z = c`, this is the
  integrated operator of `c • f`.
- `twistedDistribution_leftTranslate_of_hasCentralCharacterRep` is the case of a central `z` when
  `ρ` has central character `χ` (`HasCentralCharacterRep`). There the scalar is `χ z`.

## Provenance

These internal lemmas give the central translation and fibre-slice identities used in the
central-character reduction
(`Langlands.TraceFormula.SigmaEllipticTwistedTraceCentralCharacterReduction`).
