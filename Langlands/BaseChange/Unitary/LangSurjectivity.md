# Lang surjectivity for unramified unitary base change

This module collects the results of item U4 of the unitary stable base-change
design in the namespace `Langlands.BaseChange.Unitary`. Write
\(\widehat{\mathcal O}\) for the integers of the completed maximal unramified
extension and \(\mathrm{Fr}\) for arithmetic Frobenius.

- `langSurjective_generalLinear` solves the integral Lang equation for
  \(\mathrm{Fr}^m\) on \(\mathrm{GL}_n(\widehat{\mathcal O})\) for every
  \(m>0\). [General linear proof](LangGeneralLinear.md)
- `langSurjective_hermitianTwist` gives the same conclusion for
  every positive power \(\sigma_J^m\), where
  \(\sigma_J(g)=J\,{}^t\!\mathrm{Fr}(g)^{-1}J^{-1}\)
  and \({}^t\!\mathrm{Fr}(J)=J\). [Hermitian twist proof](LangHermitianTwist.md)
- `langSurjective_integralPoints` solves the equation for
  every positive power \(\mathrm{Fr}^m\) on the integral points of smooth
  affine groups with connected special fibre. [Smooth affine proof](LangIntegralPoints.md)
- `langSurjective_exchange` and `langSurjective_pi` give Lang surjectivity
  for the exchange automorphism and its square, and for product
  automorphisms with Lang-surjective factors. [Product proofs](LangProduct.md)
- `fixedPoints_arithmeticFrobenius_pow` identifies the fixed integers,
  fraction fields, and general linear groups for positive powers of
  arithmetic Frobenius by means of finite unramified extensions.
  [Fixed-point proof](LangFixedPoints.md)

For \(K_L=\mathrm{GL}_n(\widehat{\mathcal O})\), the split and Hermitian
Frobenius automorphisms preserve \(K_L\), giving Kottwitz's condition (a).
Lang surjectivity for exponents \(1\) and \(l\) gives conditions (b) and (c)
for every \(l\ge 1\). On a pair of general linear factors the exchange
automorphism likewise preserves \(K_L\). The exchange and square assertions
give (b) and (c) for \(l=2\) by taking the factor action to be the
Lang-surjective Frobenius action. The fixed-point identifications describe
the finite unramified fields for the Frobenius powers. See R. E. Kottwitz,
*Base change for unit elements of Hecke algebras*, Compositio Math. 60
(1986), §1, printed p. 240.

For the finite-field starting point see S. Lang, *Algebraic groups over
finite fields*, Amer. J. Math. 78 (1956), printed p. 557, Corollary to
Theorem 1. The proof pages describe the residue equations and the
successive lifting steps used for each integral action.
