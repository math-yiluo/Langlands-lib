# Crystalline norm comparison for a Harris fixed tuple

`TraitCrystalComparison` is the virtual frame condition for the abelian scheme, action, virtual Frobenius and rationalized polarization of the original fixed tuple. The comparison uses the twisted entry over the specified unramified extension.

`traitNormRealizationOfFrame` constructs the norm realization for the regular tuple from this frame. The crystalline representation sends the chosen generator to the ordered norm and respects the coefficient center. Rotation of the norm and cyclic descent prove injectivity over the extension field. The polarization identity `traitFrobenius_polarization` and the pairing in the norm frame identify the multiplier.

`traitCMTriple_frame_admissible` substitutes this construction into `traitCMTriple_test_admissible`. For the Harris place and positive exponent it gives virtual admissibility under the frame comparison, the lattice inclusion and the cocharacter condition. It does not assert existence of a frame.
