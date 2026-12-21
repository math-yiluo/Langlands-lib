# Global twisted coefficients for standard base change from the unitary torus

`unitaryOneCoefficient` proves [UnitaryOneCoefficientStatement](UnitaryOneCoefficient.md)
for every quadratic extension $E/F$ of number fields inside $\bar F$.

## Existence and arbitrary realizations

The existence part of [unitaryOneDatum](UnitaryOneDatumProof.md) supplies a
matrix realization $R$. The [centre calculation](UnitaryOneCentresProof.md)
for this $R$ supplies global data with `UnitaryOneCoordinates`. This gives
the existential clause.

For the value assertion, take any realization $R$ of the prescribed form
and any global data $A$ with those coordinates. The same centre calculation
supplies `SimpleGeometry` and describes the fixed endoscopic centre as
$1$ and the doubled image of $\operatorname{diag}(-1,-1)$. These matrices
are distinct. Indeed, equality would imply $(-1,-1)=(1,1)$ by injectivity
of `Doubling.graph` and of the diagonal pair, contradicting $-1\ne 1$
in $\mathbb C$.

## Action and determinant

Each action on characters has kernel $\operatorname{Gal}(\bar F/E)$.
The degree-index equality gives both action quotients order two, hence
both are cyclic. Write $e$ for the ambient character coordinates, $q$ for
`A.G.splitMap`, and $u$ for the coordinate on the split lattice. Since
$u(q(e(m,n)))=m+n$, each split character $x$ has representative $e(u(x),0)$.
The descent equation and the negative swap on ambient characters give
\[
 u(\theta x)=u(q(A.\mathrm{pull}(e(u(x),0))))
            =u(q(e(0,-u(x))))=-u(x).
\]
By injectivity of $u$, the twist acts by negation.

These facts place $A$ under [simpleValues_of_neg](SimpleValuesProof.md),
using [kerOneFacts](KerOneProof.md) for cyclic vanishing and
[fixedCoordinates](FixedCoordinatesProof.md) for the component orders.
Both localization kernels have order one, the relative Tamagawa factors
are $1$ and $2$, and the determinant on the moving quotient is $2$.
The resulting [global coefficients](Global.md) are
\[
 i_{\mathrm{MW}}=\tfrac12,\qquad
 \iota_{\mathrm{Arthur}}=\tfrac12,\qquad
 \iota_{\mathrm{KS}}=1.
\]
