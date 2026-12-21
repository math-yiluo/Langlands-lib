# Proof of mixed specialization on the marked column

This proof combines the analytic comparison in Steps 1–4 of AGIKMS, Theorem 6.5.1, with the restriction to the chosen standard module. It is conditional on the inputs of `MarkedMixedStatement`.

`MixedFamily.specialize` identifies the given Weyl diagram with the diagram of the long images. It composes the equalities of representatives and applies mixed specialization with the given products and chamber coordinates. Uniqueness of the extension at zero gives a single scalar for the paired path, the image and the inverse comparison.

The left matched integral, with the specified source, gives the reordering test on the refined induction. `selectedApplication` and `selectedStandard` identify the image and the top action. For even length, surjectivity of the middle inclusion makes its splitting a two-sided inverse. Applying the tensor identity pointwise to sections gives surjectivity on the whole sorted induction.

The packet formulas come from `pairedExtension`. Injectivity at zero passes to the binary operator through the Levi coordinates. The two matched integrals give convergence and regularity for the same reordering family. With the slices, `pairedDescent` gives naturality and identifies the paired map in the compact coordinates.

A nonzero vector in the marked irreducible lifts through the selected image. The top acts on this lift by a nonzero character value or by one, giving the nonvanishing test in the compact picture. Transport the comparison back through the injective image equivalence. The resulting identity yields the action criterion by `starScalar` and the star test under the scalar equation. Restricting it to the marked module gives the two successive scalars. At even length surjectivity extends the identity action of the top to every section.
