# Extracting unipotent coefficients at $V=S$

`unipotentCoefficientExtraction` proves
`UnipotentCoefficientExtractionStatement` by applying
`unipotentCoefficientExtraction_of_localization` to `unipotentLocalization`
at the given finite place $q\in S$. Compactness modulo the torus and the
stable cutoff hypothesis give the localization theorem its two key inputs.
It bounds the set of contributing central classes for each test and gives a
cutoff isolating any chosen class.

The [reduction](UnipotentCoefficientExtractionReduction.md) specializes the
three coefficient families to the empty unramified product. It uses the
cutoffs and inverse translations to extend admissible independence to the
translated families. For coefficient comparison it suffices to cut at the
identity class, which acts trivially by the torus kernel hypothesis.

* For (9.3), comparison on admissible tests with `C.EllipticInputs` gives
  equality of the two elliptic coefficients on `C.ΓEunip`.
* For (9.4), in the quasi-split case, stable indices contribute zero on
  stably null admissible tests. Under the stable span and orbital kernel
  hypotheses, comparison gives vanishing of `C.bEll h` on
  `C.ΔEunip \ C.Δunip`. Preservation of stable
  nullity by every translation is needed only for the separate assertion
  of translated independence. The identity cutoff preserves stable nullity
  by localization itself under the orbital kernel hypothesis.
