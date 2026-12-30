# Symmetry and change of chart for paired normalizers

These are elementary consequences of the word condition in `FacetNormalizerCocycle` and the definition of `Chart.rechart`.

Exchanging the fields swaps every pair of witnesses, reverses the equalities of valuations and graded reductions and leaves the word unchanged. Applying this to each pair of Galois elements proves symmetry of `PairedTransporters`.

For a change of chart by $g$, conjugate each root lift by $g$. Its two root homomorphisms and parameter are unchanged because the new chart uses the same pinned data and raw vectors. Only the outer conjugation in the definition of `IsRootLift` changes. Conjugation preserves the ordered product, and `rechart_point` identifies the new torus factor. This proves `PairedNormalizers.rechart` without changing any graded witnesses.

For inverse transporters use
$$g (g^{-1}\sigma(g))^{-1}g^{-1} = (g^{-1})^{-1}\sigma(g^{-1}).$$
Consequently, pairing the inverses of the original coboundaries suffices for pairing the inverse transporters after the two changes of chart. The wild subgroup fixes the inverses because it fixes the original elements.
