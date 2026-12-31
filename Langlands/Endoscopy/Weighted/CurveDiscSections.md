# Geometric disc frames over closed points

Let $X$ be a smooth curve over a perfect field $k$. Fix a coordinate at
each closed point. For any smooth affine group scheme on the geometric
curve, `CurveFrame.disc_section` gives a section of any of its fppf torsors
over the full family disc of each closed point $x$ of $X$.

The residue field $K$ at $x$ is finite over $k$ by local finite type and
closedness of $x$. Perfection gives separability. For $\Omega=\bar k$,
`splitCoeff` uses the separable embedding decomposition in the order

$$K\otimes_k\Omega \simeq \prod_{\sigma:K\hookrightarrow_k\Omega}\Omega,
\qquad b\otimes c\longmapsto (c\,\sigma(b))_\sigma.$$

`splitSeries` applies the projections coefficient by coefficient. It is
injective by comparing coefficients, and its inverse constructs a series
from the tuples of coefficients. Taking spectra yields `splitDisc`, a
finite coproduct of power series discs over $\Omega$.

On each branch, pull back the torsor and use `DiscLoop.smoothDiscSection`
for the smooth affine group there. The pullback adjunction gives sections
over the branch maps. Coproduct descent of these maps followed by the
inverse disc isomorphism produces the required frame on the whole disc.
This argument adapts the geometric disc section construction to closed
places with arbitrary residue degree.
