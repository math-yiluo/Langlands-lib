# The adelic Kazhdan–Patterson construction on actual curve completions

Let \(F\) be a function field over a finite field \(k\), and suppose \(F\)
contains a primitive \(n\)-th root of unity for \(n\geq1\). The index set
is the discrete curve places trivial on \(k\). At each place the local
field and its integral ring are the actual completion and its valuation
subring, recorded as `kpCurveIntegralRings`.

Kazhdan and Patterson use the \(n\)-th order Hilbert symbol of their
references (p. 38), and Weil defines it in Chapter XIII, §5,
Proposition 6 as \((x,y)_{n,K}=(\chi_{n,x},y)_K\). Here
\(\chi_{n,x}(\sigma)=\sigma(\xi)/\xi\) for \(\xi^n=x\) (Chapter IX, §5),
and \((\chi,y)_K\) evaluates \(\chi\) at the image of \(y\) under the
canonical morphism, which sends a prime element to the arithmetic
Frobenius (Chapter XII, §2). So this symbol applies the Artin map of
the second argument to an \(n\)-th root of the first. The Library's
`KTheory.hilbertNormResidue` applies the Artin map of the first
argument to a root of the second. By skew symmetry, the symbol of the
sources is the inverse of the arithmetic one.

`kpCurvePlacePairing` is this source symbol on the completion, with
values carried back to \(\mu_n(F)\) along the isomorphism induced by
the completion embedding. It is defined as the inverse of the
arithmetic pairing `KTheory.curvePlaceSteinbergSymbol`, and
`kpCurvePlacePairing_apply` writes it as the arithmetic symbol with
its arguments exchanged.

The degree is invertible in every residue field, so the tame formula
makes the pairing trivial on the two integral units. The scalar
rational diagonal is `curvePlaceAdeleDiagonal`, whose components are
the completion embeddings. On pairs of rational units the product
relation follows from `KTheory.finprod_curvePlaceSteinbergSymbol`
with the arguments exchanged. That theorem is the completion form of
`KTheory.functionFieldHilbertProduct`.

`kpCurveAdelicCocycleData` uses the actual completions and the full
integral levels. It takes centrality and coefficient maps of the local
special-linear Steinberg kernels, and homomorphic lifts of the local
integral special-linear groups. The restricted-product cocycle pulls
back those local pushouts along the determinant embeddings and
multiplies by the determinant-pairing factor of exponent \(c+1\). The
local cocycles are normalized using the supplied integral lifts.

`kpCurveAdelicRationalLift` also takes injectivity of the rational
torus-quotient projection, and premises identifying each local kernel
map on the torus defects with the inverse of `kpCurvePlacePairing`.
Under these premises the local lifts of rational root generators are
integral almost everywhere, and reciprocity kills the defects in the
descended rational lift. Its projection is the actual general linear
adelic diagonal.

The determinant factor and the torus-defect premise use the same
source symbol. Thus the coefficient group \(\mu_n(F)\) is identified
as in the sources, both locally and over the adeles. In the comparison
with the cover of Kazhdan and Patterson, the local kernel maps and
integral lifts come from their special-linear extensions of §0.1.
The arithmetic symbol in both places would give the same construction
composed with inversion on \(\mu_n(F)\), which is a different
extension in general. Take \(n=3\), \(F=\mathbb F_4(t)\), the place
\(t=0\) and a primitive cube root of unity \(\zeta\in\mathbb F_4\).
The arithmetic symbol of \(t\) and \(\zeta\) is \(\zeta\), since
Frobenius raises a cube root of \(\zeta\) to its fourth power. By the
torus formula on p. 39, lifts of \(\mathrm{diag}(t,t^{-1})\) and
\(\mathrm{diag}(\zeta,\zeta^{-1})\) then have commutator
\(\zeta^{-1}\) for the source symbol, and \(\zeta\) for the
arithmetic one.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math.
  IHÉS 59 (1984), §0.1, p. 38 (PDF p. 5), for the Hilbert symbol,
  p. 39 (PDF p. 6), for the torus formula, pp. 41–44 (PDF pp. 8–11),
  for the determinant correction and integral levels, and §0.2,
  pp. 49–51 (PDF pp. 16–18), for the restricted-product cover and
  rational lift.
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
- A. Weil, *Basic Number Theory*, 2nd ed., Springer (1973), Chapter
  XIII, §5, Proposition 6, printed p. 260, with Chapter IX, §5, printed
  p. 185, and Chapter XII, §2, printed p. 224, for the argument order
  of the Hilbert symbol used by Kazhdan and Patterson.
  [DOI 10.1007/978-3-662-05978-4](https://doi.org/10.1007/978-3-662-05978-4)
- C. C. Moore, *Group extensions of p-adic and adelic linear groups*,
  Publ. Math. IHÉS 35 (1968), §7, p. 34 (PDF p. 30), for the
  Hilbert-symbol product relation in the common global coefficient group.
  [DOI 10.1007/BF02698923](https://doi.org/10.1007/BF02698923)
