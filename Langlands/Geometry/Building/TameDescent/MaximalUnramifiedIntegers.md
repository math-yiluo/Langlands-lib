# Finite free extensions of maximal unramified integer rings

Let \(L/F\) be a finite valued intermediate extension in the separable closure
of \(F\), and \(j\) an identification of separable closures over \(L\).
`inertiaFixedFieldIntegerMap_isIntegralClosure` shows that the integer ring
of \(L^{\mathrm{ur}}\) is the integral closure of the integer ring of
\(F^{\mathrm{ur}}\) along `inertiaFixedFieldMap`.
`MaximalUnramifiedIntegersStatement` asserts that if
\(L^{\mathrm{ur}}/F^{\mathrm{ur}}\) is finite separable, the induced map of
integer rings is finite free. `maximalUnramifiedIntegers` proves it from
`inertiaFixedFieldIntegerMap_finite_free`.

The inclusion of the two maximal unramified fields carries their valuation rings
into one another. The upper valuation ring is the integral closure of the
lower valuation ring in the upper field.

The proof applies the spectral valuation criterion for integrality over the
integer ring of the original local field. The identification of separable
closures preserves valuation inequalities, so this same criterion describes
the upper valuation ring. The lower valuation ring is integral over the
original integer ring. Integrality therefore ascends to the lower valuation
ring and descends back to the original integer ring by transitivity.

When the extension of maximal unramified fields is finite separable, the
integral closure is finite and torsion free over the lower discrete valuation
ring, hence finite free. These are the coefficient hypotheses for affine
Weil restriction of the upper integral group models.

For the local-field background, see Serre, *Local Fields* (1979), Chapter I,
§4, Proposition 8 (finiteness of integral closures in separable extensions),
Chapter II, §2 and Chapter III, §5. The registered source is
`serre-1979-local-fields` with SHA-256
`109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`. The proof uses the Library's spectral valuation
criterion and Mathlib's finiteness and freeness theorems for integral closures.
