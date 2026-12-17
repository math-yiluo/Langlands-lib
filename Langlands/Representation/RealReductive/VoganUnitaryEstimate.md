# Compact types in unitary representations with imaginary parameter

`HilbertRepresentation.HasImaginaryParameter` requires a scalar infinitesimal character on the Harish-Chandra module. On some split Cartan of the complex Lie algebra, a parameter for that character must have zero real part on each element of the derived algebra giving a real grading.

`HasImaginaryParameter.exists_compactType_of_embedding` takes a unitary representation with this property. Every nonzero Hilbert representation embedded in it by an equivariant linear isometry contains a compact type satisfying `MeetsGradingBound` in its Harish-Chandra module. The isometry transfers unitarity and the action of the enveloping center. Density gives a nonzero Harish-Chandra module. We choose a compact flag and the corresponding symmetric weight basis, apply `SymmetricWeightBasis.exists_gradingBound` with the unitary form, then extract an irreducible compact type by `exists_compactType_of_gradingBound`.

`HasImaginaryParameter.exists_compactType_of_sum` applies the embedding result to each summand of a finite orthogonal decomposition into irreducibles. This is an internal application of the Lie algebra estimate to the problem of finding fine compact types in unitary principal series.
