# Abel matching for positive convolution powers

`radialSource` and `radialTarget` are the compactly supported continuous
functions on $G=\mathrm{GL}_k(\mathbb C)$ obtained by restricting
`weightedRadialCutoff n C` and `radialCutoff 1 C` from `KPArchRadialTest`.
Here $n>0$ and $C$ is real. Compact support on the open group follows
because the relevant compact singular value boxes consist entirely of
invertible matrices. Both functions are `BiUnitary`, meaning invariant
under left and right multiplication by unitary matrices.

Write $F$ for the source and $H$ for the target. The identity for
`abelIntegral` of the radial transfer gives
$\mathcal A F(t)=\mathcal A H(nt)$ by `abelTransform_restrict`, since
$e^{nt_i}=(e^{t_i})^n$. For any one Haar measure on $G$,
`abelTransform_radialSource_powers` gives
$$\mathcal A(F^{*(j+1)})(t) = n^{-kj}\mathcal A(H^{*(j+1)})(nt).$$
The index $j$ of `compactlySupportedMulConvolutionPowers` starts at zero.

The proof of `abelTransform_powers` works for any compactly supported
continuous biunitary pair satisfying the first identity. Group convolution
retains right invariance from the second factor and left invariance from
the first by a left Haar substitution. At each inductive step the normalized
Abel transform turns convolution into additive convolution times the same
constant on both sides. Dilation on the real logarithmic diagonal has
Jacobian $n^k$, so pulling back the integrand supplies one additional factor
$n^{-k}$.
