# The real differential and the central weights of the Harris CM coefficients

`cmHarrisCoefficientCentralWeights` proves
`CMHarrisCoefficientCentralWeightsStatement` for the coefficient action
`cmHarrisRealCoefficientRep`. It constructs the complex Lie differential on
\(V=\mathbb C\otimes_K W\), establishes the internal direct sum for the positive
real scalar weights, and computes the differential on each summand.

## The differential in the real chart

The tensor tower and the signature charts identify the complex coefficient
algebra with a pair of complex matrix factors at each real embedding \(\tau\).
In these coordinates the involution exchanges the two factors and applies
the signature transpose \(T_\tau\) to each. For a Harris Lie vector
\((c,(X_\tau)_\tau)\), the equation \(Y+Y^\ast=c1\) and the given first
factors determine \(Y\) uniquely. Its factors are
\[
  \bigl(X_\tau,\ T_\tau(cI-X_\tau)\bigr).
\]
Transport this element back to the coefficient algebra and use
`AlgebraicRepresentation.tangentDifferential` on the point with algebra
coordinate \(1+\varepsilon Y\) and multiplier \(1+\varepsilon c\).
The lift preserves addition and scalar multiplication. For a commutator,
the multiplier derivative is zero, and the commutator of the lifted elements
satisfies the tangent equation with the required first factors. Uniqueness of
the lift and the additivity, linearity and commutator rules for
`tangentDifferential` give the complex Lie homomorphism.

For a real tangent curve, `cmHarrisRealCoefficientMap` has first matrix factors
given by the real chart and second factors given by their entrywise complex
conjugates. The multiplier is the included real multiplier. The entrywise
derivatives give the derivative of the full matrix family. Differentiating the
similitude equation at the identity shows that this derivative satisfies
\(Y+Y^\ast=c1\), so the same uniqueness calculation identifies it with
the lifted tangent. Inversion at the identity gives the negatives of the
unit and multiplier derivatives.

The coordinate ring in `SimilitudeCoordinates` uses the coordinates of the
unit and its inverse in a scalar-extended finite basis, and the multiplier
and its inverse. Each of these curves has value and derivative at zero
given by the constant and \(\varepsilon\) coefficients of the corresponding
dual-number point. Polynomial induction, using the product rule, extends
this agreement to all regular functions. Naturality specializes the
universal action along the classifying maps of the real curve and of the
dual-number point. Tensor-product induction then gives the derivative of
every scalar matrix coefficient \(t\mapsto \ell(\rho(\gamma(t))w)\) required
by `IsHarrisDifferential`.

## The positive scalar weights

Over each coefficient algebra \(S\), `scalarSimilitude` sends \(r\in S^\times\)
to \((rI,r^2)\). The real coefficient map carries the real split scalar to
this point for the image of \(r\) in \(\mathbb C^\times\). Over the Laurent
algebra \(\mathbb C[T,T^{-1}]\), apply the scalar point \(T\) to the constant
extension of a vector \(v\). The result has a finite Laurent expansion
\(\sum_m T^m v_m\). Naturality at \(T=1\) gives \(\sum_m v_m=v\). Translation
\(T\mapsto rT\) scales the coefficient of degree \(m\) by \(r^m\).
Naturality and multiplicativity identify the translated action with the
action of the constant scalar \(r\) on the expansion, so
\(\rho(rI,r^2)v_m=r^m v_m\). Restricting to \(r>0\) proves spanning by the
stated real scalar weight spaces. This coefficient argument follows the
group-algebra expansion in Milne, *Algebraic Groups* (2017), Theorem 12.12,
printed pp. 234–235.

Scalar conjugation fixes the lifted tangent. The conjugation rule for
`tangentDifferential` therefore makes the differential commute with the
scalar action and preserve each weight space. The real scalar curve
\((e^t I,e^{2t})\) has tangent \((2,I)\). On the weight-\(m\) space,
its character is \(e^{mt}\), with derivative \(m\) at zero. The curve
comparison and separation by linear functionals give this action of the
central generator on the vector itself. Distinct integers give distinct
complex eigenvalues of that operator. Independence of its eigenspaces
gives independence of the weight subspaces, which together with spanning
proves the internal direct sum.

The coefficient representation used here is the one in
`HarrisTaylorCMBettiCohomology`. The use of complexified algebraic
coefficient representations for these Shimura varieties is described by
Kottwitz, *On the \(\lambda\)-adic representations associated to some simple
Shimura varieties* (1992), §1, printed p. 655.
