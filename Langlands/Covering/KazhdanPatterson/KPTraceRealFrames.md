# Real singular frames with prescribed singular values

`RealSingularFrames H u L R` expresses the real singular value
decomposition with a specified list \(u\) of positive values.
The matrices \(L,R\) have orthonormal columns and satisfy
\[
 HR=L\operatorname{diag}(u),\qquad
 H^{\mathsf T} L=R\operatorname{diag}(u).
\]
These are the equations used in `KPTraceBorderPolar`.

`exists_realSingularFrames` converts `HasSingularSquares` for the
complexification of \(H\) and the list \(u^2\) into real singular
frames. Comparing characteristic polynomials after mapping to
\(\mathbb C\) proves equality of the characteristic polynomials
of \(H^{\mathsf T}H\) and \(\operatorname{diag}(u^2)\). The real
spectral theorem then gives an orthogonal conjugating matrix \(R\).
This uses the same spectral argument as `KPArchCartan` in arbitrary
dimension. Set \(L=HR\operatorname{diag}(u)^{-1}\) and use the Gram
identity to check the two equations and orthogonality.

For a real diagonal matrix with distinct positive entries \(x\), adjoin
a first row \((t,v)\) with \(t>0\). `exists_realSingularFrames_border`
uses `columnSpectrum_eq` and `extendRow_hasSingularSquares` to obtain
real frames on the simple spectral domain. With \(P=t\prod_i x_i\),
`exists_realSingularFrames_border_sq` specializes this to
\(v^2=\texttt{columnSquares}(x^2,P^2,y^2)\) for \(y\) in
`columnDomain x P`. The new singular values are \(u=\texttt{withProduct}(P,y)\).

`realColumnWeight_of_continuous` applies to a continuous real function
\(s\) of the off-diagonal row entries, positive at zero, satisfying
\(2^{k+1}s(v)^2=\det(1+LR^{\mathsf T})\) for every such decomposition
of the bordered matrix of size \(k+1\). It proves
\(s(v)=\texttt{realColumnWeight}(x,u)\) on the squared spectral domain.
The squares agree by `det_one_add_border_polar`. Every nonzero multiple
of \(v\) still has all coordinates nonzero, hence comes from the same
domain by bijectivity of the column parametrization. The square is
strictly positive there. The intermediate value theorem on the segment
from zero to \(v\) fixes the sign.
