# Exponentiating the projection to the covering Lie algebra

`CoverDifferential.exists_exponential` is an intermediate result for the
Lie projection. Let $i:H\to G$ have injective differential $f$, with $H$
simply connected and $G$ smooth affine over a nonarchimedean local field
of characteristic zero. Assume the Waldspurger group bound on $G$. If $X$
is topologically nilpotent and $X-fY$ is central in the Lie algebra of $G$,
then $Y$ is topologically nilpotent and has a rational exponential in $H$.

The equality $f[Y,U]=[X,fU]$ intertwines the two adjoint differentials.
`root_adjoint` transfers each geometric eigenvalue on the cover to the
ambient adjoint differential. Indeed the map on coordinate spaces stays
injective after field extension by flatness, and `coordinateTensorEquiv_baseChange`
identifies the extended linear maps with the extended matrices. A nonzero
eigenvector thus maps to a nonzero eigenvector with the same eigenvalue.

As in `LocalExponentialProof`, put $p$ equal to the residue characteristic
and choose $R$ with $R^{p-1}=|p|$, $0<R<1$. The power limit at $X$ gives
an eigenvalue bound of absolute value less than one. Realizing the eigenvalue
on a torus and applying the splitting field estimate sharpens this to less
than $R$. Apply this to the adjoint representation of $G$ and use the
intertwining above. Injectivity of $f$ gives $\dim H+1<p$ from the ambient
dimension bound. Thus `CoverDifferential.spectral_bound` gives the same
strict radius bound in every matrix representation of $H$.

`LocalExp.forward_spectral` gives convergence of each matrix exponential
series. Its terms tend to zero, so the powers themselves tend to zero since
$|m!|\le 1$. Finally `LocalExp.exists_rational_exp` gives a single rational
point realizing all these exponentials.
