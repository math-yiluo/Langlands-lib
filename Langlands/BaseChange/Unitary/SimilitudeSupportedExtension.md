# Killing a supported norm class by extension of the coefficient algebra

The projections from the adèles separate elements and allow extension by zero in each component. These two properties persist after tensoring with the cyclic field. For a fixed-algebra unit supported at one place, insert both entries of a local resolution preimage into the corresponding tensor products, with identity entries elsewhere. Naturality of the resolution and separation by projections show that the resulting pair maps to the original unit.

This gives `supported_extension_eq_one` when the resolution is surjective at the designated extended completion. This argument derives the global assertion for supported classes directly from the local hypothesis.

An embedding of the Galois field into the coefficient ring suffices for surjectivity of the resolution. It gives the fixed algebra a scalar structure over that same splitting field. `pushoutTensorNormSurjective` supplies the norm preimage, and the scalar multiplier can be taken to be one.
