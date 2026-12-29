# Rational maximal tori through geometrically toral elements

`Langlands.Endoscopy.LieTrace.TorusChartsProof.torusCharts` proves
`TorusChartsStatement` of [`OrdinaryBounds`](OrdinaryBounds.md). Let $F$
be a characteristic-zero field, $K$ an algebraic closure and $G$ connected
reductive over $F$. Suppose $x\in\mathfrak g(F)$ becomes conjugate over
$K$ to an element of the Lie algebra of a maximal torus of $G_K$. Then
there is a maximal $F$-torus in $G$ with a tangent vector mapping to $x$.
The conclusion allows singular semisimple elements.

## Proof

1. All tori over $K$ split by `torusFiniteGaloisSplitting` and algebraic
   closedness. Every tangent vector of a split torus is semisimple by
   `Lie.isSemisimpleElement_of_isSplitTorus`. Here semisimplicity means
   geometric semisimplicity of the tangent matrix in every matrix
   representation. It is preserved by the differential of a group
   homomorphism, by restriction of representations.
2. `GeometricLie.kernelBaseChangeEquiv_symm_adjoint_extend` identifies the
   prescribed conjugation with the tangent map of the inner automorphism
   of $G_K$ coming from the conjugating point. Apply preservation of
   semisimplicity first to the torus inclusion and then to the inverse
   inner automorphism. The composite with the original inner automorphism
   acts identically, so the scalar extension of $x$ is semisimple.
3. `semisimple_of_extension` descends this property, following the matrix
   argument in `Weighted.GeometricLie.semisimple_of_toral`. For each
   representation over $F$, the tangent matrix over $K$ of the extended
   vector in the extended representation is obtained by mapping the
   entries of the original matrix. Its minimal polynomial is the image
   of the original minimal polynomial by `SeparableSlice.minpoly_map`.
   The image polynomial is separable by `SeparableSlice.separable_minpoly`,
   so the original polynomial is separable too. It annihilates the matrix
   over $F$, proving geometric semisimplicity there.
4. `chart_of_semisimple` applies
   `Lie.exists_isMaximalTorus_forall_tangent_of_pairwise` to the list
   containing only $x$. The pairwise centralization requirement is empty
   and smoothness follows from reductivity. Its maximal torus, inclusion
   and tangent lift give the required `TorusChart`.
