# Finite-dimensional relative cohomology for admissible representations

`HarishChandraPair.finiteDimensional_tensorCohomology` applies to a finite-dimensional
Lie algebra \(\mathfrak g\), an admissible representation \(V\) of the pair group
\(K\), and a finite-dimensional coefficient \(W\). The adjoint action on
\(\mathfrak g\) and the action on \(W\) must have continuous scalar coefficients
on \(K\).

`finiteDimensional_equivariantTensorCochains` applies to every
\(K\)-equivariant alternating form on \(\mathfrak g\) valued in \(V\otimes W\).
The universal property of the exterior power turns it
into a map \(\bigwedge^q\mathfrak g\to V\otimes W\). Evaluation against the dual
of \(W\) gives the injective identification with an intertwiner
\[
\bigwedge\nolimits^q\mathfrak g\otimes W^*\longrightarrow V,\qquad
(x,\ell)\longmapsto(\mathrm{id}_V\otimes\ell)c(x).
\]
The inverse action in the dual cancels the action on \(W\) in the evaluation
pairing. The Lean proof checks equivariance on exterior generators and pure
tensors. Its linear map is injective because the exterior universal property,
double dual identification, finite-dimensional contraction, and tensor
currying are linear equivalences.

Scalar continuity on the exterior power follows by expanding the alternating
evaluations in a finite basis. On the dual it follows by evaluating at vectors
of \(W\) and composing with inversion. The tensor action preserves scalar
continuity by bilinearity and finite-dimensional expansion.
`finiteDimensional_intertwiningMap_of_isAdmissible` therefore makes the space
of intertwiners finite-dimensional. Relative cocycles form a subspace of the
equivariant cochains, and their quotient defines the finite-dimensional
cohomology in each degree.

The exterior-power description is the argument behind the cochain complex
\(\operatorname{Hom}_K(\bigwedge^q\mathfrak p,V)\) in A. W. Knapp and
D. A. Vogan, *Cohomological Induction and Unitary Representations* (1995),
(2.127a), printed pp. 164–165. Here the cochains are used through their
inclusion into alternating forms on the entire Lie algebra, so the
finite-dimensional estimate requires no choice of an invariant complement.
