# Compact boundary model for covering local finiteness

`CoverLocalFinitenessData.BoundaryModel` describes Hilbert spaces, a
holomorphic equation \(\mu(s)x=\eta(s)x\), and continuous linear smoothing
operators \(K_k\) into the covering growth space at a fixed exponent
\(R_0\) and level \(L\). The left operator is an embedding at the base
point \(s_0\), and the right operator is compact there. For the selected
equation \(i\) with \(c_i(s_0)\ne0\), `combinedSmoothing` is
\(K(s)=\sum_k (b_{ik}(s)/c_i(s))K_k\). The model requires \(\eta(s_0)\)
to vanish on \(\ker K(s_0)\). It also lifts every covering solution at
exponent \(R\ge R_0\) to a solution of the Hilbert equation whose smoothing
has the pointwise values of the normalized covering convolution.

`finiteType_on_of_boundaryModel` adapts the argument in
`Langlands.Global.AdelicLocalFinitenessBoundaryReduction` to these
operators and the actual covering growth space. The left operator admits
a continuous left inverse at \(s_0\) by closedness and orthogonal
complementation of its range. Composing with this inverse exhibits the
Hilbert equation as a Fredholm family in the sense of
`exactFiberFredholmCriterion`. That criterion gives holomorphic generators
whose range at \(s_0\) is the exact kernel. If a generator combination
smooths to zero there, the model's compatibility implies that both sides
of the Hilbert equation vanish. Injectivity of the left operator and the
generators forces the coefficients to vanish. Point evaluations then give
injectivity of the smoothed family on a smaller neighbourhood.

The normalized convolution equation reproduces every covering solution
in the range of this family. Continuous inclusion of the growth spaces
gives witnesses on the same neighbourhood for all \(R\ge R_0\). The
theorem takes the boundary model as an input.
