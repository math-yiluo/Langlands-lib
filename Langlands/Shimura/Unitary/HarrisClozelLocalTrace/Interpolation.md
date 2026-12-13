# Fixed-field samples and interpolation at zero

`line_degree` proves by induction on a multivariate polynomial that its
restriction to an affine line has uniformly bounded degree. A second
induction, `polynomial_estimate`, bounds polynomial values on bounded
inputs and controls their differences for close inputs. The constants
are expressed as integer shifts of powers of the uniformizer valuation.

Write \(q=v(\pi)<1\) for the multiplicative valuation of a uniformizer.
Take nonzero integral scalars \(s_i\) with
\(v(s_i-s_j)\ge q^H\) for distinct indices. Suppose a polynomial \(f\) of
degree at most \(D\) satisfies \(v(f(s_i^{-1}))\le q^R\) at \(D+1\) such
nodes. Lagrange interpolation at zero gives
\(v(f(0))\le q^{R-DH}\). Indeed each factor of a basis polynomial there
has value \(s_i/(s_i-s_j)\) and valuation at most \(q^{-H}\). The
ultrametric inequality then gives `sample_bound`.

`samples` constructs \(2^h\) scalars fixed by the field involution \(c\).
Begin with 1 and at each step replace each \(s\) by both \(bs\) and
\(1+bs\), where \(b=\pi c(\pi)\). Since \(v(b)=q^2\), these scalars have
valuations between \(q^{2h}\) and one, and their pairwise differences
have valuations at least \(q^{2h}\). This uses no restriction on residue
characteristic or ramification.

## Origin

This is an internal step of the [local trace proof](../HarrisClozelLocalTraceProof.md).
The application is the regular-set nonvanishing used in L. Clozel, *Représentations
galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), proof of Proposition 4.11, printed pp. 129–130
after (4.21). The auxiliary argument here is derived directly for that application.
