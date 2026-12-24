# Right convolution of a relative packet

`RelativeSpectralData.convolution_comparison` takes a smooth family
$\Phi$ and a symmetric family $\Psi$ represented by the induced test
convolutions of its terms, as in [the averaging formula](AdelicRelativeSpectralAverage.md).
For a positive matrix representation rank and an isometry satisfying the
relative packet identity it proves
$$
 \bar E\Psi=\int \varphi(y)\,R(y)(\bar E\Phi)\,dy
 \quad\text{in }L^2([G]).
$$

The proof adapts the compact support and finite expansion arguments of
`AdelicWavePacketConvolutionAssembly` to the relative coordinates.
For each component the spectral integration uses
$\kappa\,d\mu_{m_i}$, with $1/n_i$ outside the integral. Joint continuity
of the Eisenstein family on imaginary parameters and compact support of
the coefficients give continuity of the packet integral. Compact support
of the test as well lets Fubini move the right convolution inside this
integral.

`continuations` obtains Eisenstein continuations from the uniform
asymptotics theorem, both for the original forms and for those in the
finite expansions of their induced convolutions. The new coefficients
are products of the original coefficients with entire coefficients
restricted to the imaginary relative chart. Thus they remain smooth
and compactly supported. Reindexing the pairs of finite indices gives
a smooth presentation of $\Psi$, whose membership in the symmetric space
is already given. The convolution identity from
`imaginaryEisensteinConvolution_of_meromorphicContinuation` and the same
reindexing identify the convolved packet sum with this new packet sum.

Finally `relativeTransformSum_descent` gives left invariance by comparing
representatives of equal cosets. `canonicalL2IntegratedAction_ae_eq` and
`canonicalL2Smoothing_eq_rightConvolution` identify the integral on the
quotient with right convolution of the packet representative. Applying
the packet identity to both families now gives equality almost everywhere.
