# Positive trace approximation on archimedean tensors

For a number field and rank $n$, `KPArchPureKernel` means that a smooth compact kernel on the infinite adelic group is the product of continuous compactly supported functions in the completion coordinates. Global smoothness is part of the ambient space. `kpArchTensorSpace` is the algebraic complex span of these kernels. A left translation acts coordinate by coordinate, hence preserves pure kernels and their span.

## Detection by a single tensor

`kpArchTensorIntegral` transports the integral for the product Haar measure to the finite product of the completion groups and separates the factors. For any identity neighborhood, choose a product neighborhood inside its inverse image in these coordinates. Take the normalized local functions from `exists_normalizedInfiniteLocalTest` in `Langlands.TraceFormula.ArchimedeanTensorTraceDetection` and form their smooth tensor. The product integral computation for the functions and for their norms gives integral and absolute integral one, as in the normalized tensor construction of that module.

Given a nonzero vector $x$ in a unitary representation, choose the neighborhood where the orbit differs from $x$ by less than half its norm. The normalized average lemma gives a nonzero integral of the orbit against this tensor. Changing from the product measure to an arbitrary Haar measure introduces a strictly positive scalar. Thus `exists_kpArchPureKernel_ne_zero` detects $x$ by a pure kernel.

## Joint approximation in positive rank

`KPRealizedArchTrace.tensor_squareSystem` restricts the integrated operators to the tensor space. Detection gives a nonzero operator in every irreducible representation. Translation covariance follows from translation stability, and intertwiners still commute with integration. The integrated correlation is the adjoint square, which is trace class by the archimedean trace class theorem. These properties give a square system for the traces of correlations.

`KPNormalizedArchTrace.tensor_approximate` adjoins the finite family realizing a normalized trace to an arbitrary family of realized traces. The constant one belongs to the closure of the simultaneous square values. Projecting continuously to the original family and the finite weighted sum gives the pair of constant one and scalar one in the closure, with nonnegative real parts in the original family. This is product topology approximation and imposes no uniformity across an infinite family.
