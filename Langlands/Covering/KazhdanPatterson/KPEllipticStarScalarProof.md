# Scalar invariance of the corrected star lift at elliptic powers

`Langlands.KazhdanPatterson.kpEllipticStarScalar` proves
`KPEllipticStarScalarStatement`. Let \(F\) be a nonarchimedean local field of
characteristic zero containing a primitive \(n\)-th root of unity, with
\(n,r>0\). Take the Steinberg cover of the statement with either Hilbert
pairing convention and integer determinant twist \(c\). If \(x^n\) is regular
elliptic and \(z^n=1\) in \(F^\times\), then
\[
  (zI_r x)^* = x^*.
\]
Here the star is `kpTwistedStarMap`. The proof compares the two lifts
inside the same cover, using the explicit sign in `MetaplecticStarMap`.

The Steinberg defect hypothesis and skew symmetry give the diagonal
cocycle formula by `steinbergKPCocycle_diagonal`. Including the twist
changes the torus parameter from zero to \(c\). For odd \(n\),
`kpTwistedStarMap_scalar_mul_of_odd` gives the extra factor
\(s(z^n I_r)=1\), where \(s\) is the normalized section.

## The even-degree sign

Suppose \(n\) is even. Write \(P\) for the characteristic polynomial of
\(x\), \(R\) for `kpRootSumDiscriminant` at \(x\), and \(m\) for the number
of increasing pairs of indices in `Fin r`. Over an algebraic closure,
`diagonalize` diagonalizes \(x^n\). Its eigenvalues are distinct, so the
commuting matrix \(x\) is diagonal in the same basis. Write its entries as
\(d_i\). No sum \(d_i+d_j\) with \(i\ne j\) vanishes, since opposite entries
have equal even powers. Conjugation invariance and the diagonal formula
give \(R=\prod_{i<j}(d_i+d_j)\ne0\) after scalar extension.

Each \(d_i^n\) has degree \(r\) over \(F\) by ellipticity. Since
\(d_i^n\in F(d_i)\), the minimal polynomial of \(d_i\) has degree at least
\(r\). It divides \(P\), hence equals \(P\). The same argument applies to
\(zI_r x\), whose \(n\)-th power equals \(x^n\).

In \(E=F[X]/(P)\), let \(a\) be the class of \(X\) and set
\[
  b=\frac{(-1)^r P(-a)}{2a}.
\]
The power-basis norm formula gives \(N(a)=\det x\). In `norm_second`,
the maps \(a\mapsto d_i\) exhaust the embeddings of \(E\) by injectivity
and the degree count. Under the \(i\)-th embedding, \(b\) becomes
\(\prod_{j\ne i}(d_i+d_j)\). Multiplying over all embeddings counts each
unordered pair twice, so \(N(b)=R^2\). In particular both arguments of
the symbol are nonzero.

Let \(w\) denote the image of \(z\) in \(E\). For the translated matrix the
three inputs \((a,b,R)\) become \((wa,w^{r-1}b,z^m R)\), by scaling each
pairwise sum. `sign_eval` computes both signs in \(E\). Indeed, each monic
irreducible characteristic polynomial contributes just one normalized
factor. Evaluation at the chosen root identifies its root field with \(E\)
by equality of dimensions, and the conic equation defining triviality
of the quadratic Hilbert symbol transports through this isomorphism.

Write \((\ ,\ )_K\) for the quadratic Hilbert symbol over \(K\).
`hilbert_norm` uses `hilbertNormResidueNorm` in degree two and
`hilbertNormResidue_quadratic` to give \((u,w)_E=(N(u),z)_F\).
Consequently \((w,b)_E=1\), and \((w,w)_E^{r-1}=(z,z)_F^{r(r-1)}=1\).
The other cross term is \((z,\det x)_F^{r-1}\). The base-field factor
\((-1,R)_F\) acquires \((-1,z)_F^m=(z,z)_F^m\). Thus `sign_change` proves
\[
 u(zI_r x)=\alpha\beta\,u(x),\qquad
 \alpha=(z,\det x)_F^{r-1},\quad \beta=(z,z)_F^m,
\]
where \(u\) denotes `kpStarSign`.

## Cancellation in the cover

View signs as central coefficients via `kpSignRootOfUnity`. Put
\(k=\binom n2\) and write \(H\) for the chosen pairing.
`choose_pairing` gives \(H(a,b)^k=(a,b)_F\) for base-field units, since
\(k=(n/2)(n-1)\), the half-power is quadratic by `kpHilbertPairing_pow_half`,
and \(n-1\) is odd. Write \(D(g)=H(\det g,\det g)^{-ck}\) for the
determinant correction. Skew symmetry cancels the cross terms in
\(D(gh)\), so \(D\) is multiplicative.

For \(X=s(zI_r)\) and \(Y=s(x)\), `sectionMap_diagonalUnits_pow` gives
\(X^n=\beta D(zI_r)^{-1}\), with one quadratic symbol per increasing pair.
By `commutator_scalar_lift`, the central commutator satisfies
\[
 [X,Y]^k = \big(H(z,\det x)^k\big)^{r(2c+1)-1}=\alpha.
\]
The central commutator power formula gives
\(\alpha(XY)^n=\beta D(zI_r)^{-1}Y^n\). Every lift of the same element
has the same \(n\)-th power. Multiplying by the translated sign and
correction therefore gives
\[
 D(zI_r x)u(zI_r x)(XY)^n
   = D(x)u(x)\beta^2Y^n = D(x)u(x)Y^n,
\]
as required.
