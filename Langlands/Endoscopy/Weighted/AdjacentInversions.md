# Inversions in the centralizer of an adjacent reflection

The exceptional reflection tests for Mœglin–Waldspurger I.6.3(13) need a
condition on the whole centralizer. Suppose the chosen representatives
have exactly one negative direction for the reflection and its index is
fixed. The signed multiplication law shows that every commuting element
fixes this index. The inversion set of such an element is invariant under
the reflection. `orientationAt` separates the elements that preserve the
sign there from those that preserve it after multiplying by the reflection.

For an element preserving the sign, `Adjacent.centralFactors` uses the
inversion factors on their actual support and trivial coroots elsewhere.
The reflection acts trivially on scalars. Assume it preserves the root
values of the point and the argument functions are constant on the paired
indices. The distinguished index is absent, so the paired parameters
agree. Assume also that the two simple-root evaluations agree on the
signed coroots and that the reflection exchanges these evaluations with
inversion. Then `Inversions.product_mem` applies and `inversion_mem`
puts the product in the simultaneous kernel when scalars have square roots.

`corrected_slice` applies this to a corrected cochain shifted in the
original torus. It assumes the shifted pair is a cycle trivial at the
reflection, and that the shifted word ratios for sign-preserving elements
fix the pinning vector. The kernel criterion for this vector supplies the
other part of the product. The auxiliary coordinate is one, and the
cocycle law covers elements of either sign.

`Words.ratio_shift` identifies the shifted word ratio after a chamber
change by multiplying the conjugator on the left by the torus element.
`Words.ratio_fixes` proves the required fixedness whenever the two
resulting words carry a common source vector to the pinning vector.
