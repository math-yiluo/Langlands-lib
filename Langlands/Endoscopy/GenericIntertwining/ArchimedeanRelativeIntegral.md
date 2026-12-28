# Smooth products along a relative classical path

`RelativeGrading.real_product` and `RelativeGrading.complex_product` derive conditional smooth product identities for the normalization of AGIKMS v3, Proposition 1.7.2. The construction uses directions only for nonzero restricted weights. In particular folded labels in the Levi can have zero restriction.

## Data and hypotheses

* The three classical Levi lattices $L,M,N$ are standard. The two signed permutations $p,q$ are relative between successive lattices. `ClassicalWeight.Realizes` identifies their weight path $P$, split central defect $x$ and cocharacter sums. In particular the integral identity $x=\operatorname{defect}(p,q)$ holds in the ambient lattice.
* In the real reductive group model there are three parabolic pairs and compact Weyl lifts $a,b,w$ between the first two, the last two and the first and last pairs, respectively. A faithful frame over a characteristic zero matrix field reads the representatives as the monomial matrices for $p,q,q\circ p$.
* `RelativeGrading` gives the weight directions at the three compact labels, positive integral degrees and nonzero real scales. The root bases are Cartan paired. The common nonnegative volume scale $r$ is nonzero.
* The Hilbert representation of the initial zero Levi subgroup is irreducible and unitary. `WallTests` holds with these root bases, volume scale, representation and the spectrum constructed below. `BlockAction` holds in the same subgroup with the signed block determinants of the matrix parameter.
* The matrix parameter is bounded and its twist fits $L$. Over the reals the component character is `component`. The block tests take determinants at $j$ for split and orthogonal twists and at $-1$ in the complex Weil subgroup for a unitary twist. Over the complex numbers the twist is split, the component character is trivial and the block tests take determinants at $-1$.
* The additive character parameter $u$ is a unit. The positive self-dual scale $m$ satisfies $m^2=|u|$ over the reals and $m=\lVert u\rVert$ over the complex numbers.

## Construction and proof

`realBlocks` and `complexBlocks` use the adjoint action at the weights of $P$, with initial weights contained in `positiveWeights L`. Compactness of the weight images follows from boundedness by `Parameter.toClassical_compact`. The resulting finite Weil presentations give the blocks, which `RelativeGrading.spectrum` groups by direction. The pinned scalars use `RelativeGrading.constants` with `realLambda` over the reals and constant one over the complex numbers.

`classicalFold` constructs the absolute and folded paths. The determinant comparisons in `ArchimedeanAdjointSigns` and `BlockAction.correction` produce the correcting element $z$ with $w=ba z$ on representatives, and identify the action of $z^{-1}$ with the torus value at $x$. The model determinant formulas give the determinants needed by `RelativeGrading.returnValue`. The real or complex return theorem of `ArchimedeanClassicalReturn` equates the resulting scalar to the same torus value. For the real case the form hypothesis follows by distinguishing the three diagram twists.

The trace axes and return scales then allow `RootSpectrum.pinnedAt_product` to yield `IntegralData.ProductLaw` for the first integral, the second in transported coordinates and the direct integral. This deduction leaves the geometric grading, the wall tests and the representation-theoretic block tests as inputs.
