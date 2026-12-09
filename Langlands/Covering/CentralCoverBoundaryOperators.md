# Operator assembly on the covering boundary

The boundary Hilbert space is a finite \(L^2\) direct sum. Its indices consist of a folded component, a central orthant and an optional residual direction. The coordinate without a residual direction uses the corresponding orthant box. Each residual coordinate uses the positive region of that orthant.

The left-hand operator pulls back to the full frame and restricts the component and residual operators to these regions. `CoverBoundaryLhsEmbeddingStatement` turns a norm bound by the sum of the coordinate norms into a topological embedding of the input Hilbert space. The proof uses the isometry of the pullback and the finite direct sum norm estimate.

The right-hand operator first applies the parameter-dependent combination of the smoothing maps and then restricts the folded components to the orthant boxes. Its residual coordinates vanish. Compactness follows from the compactness of the box operators and finite assembly. The left family is weakly holomorphic for holomorphic residual coefficients, and the right family is weakly holomorphic for a weakly holomorphic combination map.

The construction adapts the operator step in Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*, §7.4. The linear implementations are `AdelicLocalFinitenessLeftOperators` and `AdelicLocalFinitenessBoundaryModelConstruction`.
