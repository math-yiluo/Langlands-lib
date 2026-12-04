# Smoothness and finiteness under operators on archimedean slices

The module `Langlands.Global.AdelicSliceOperatorAutomorphy` applies a linear operator
\(L\) on the smooth functions on \(G(F_\infty)\) to the infinite slices of a smooth adelic
function. Let \(f\) be smooth on \(G(\mathbb A)\) (`IsAdelicSmoothFunction`): it is
continuous, each infinite slice \(b \mapsto f(\cdot\, b)\) is smooth, and \(f\) is right
invariant under an open subgroup of the finite adelic points.

## Definitions

`adelicSmoothSlice` is the slice of \(f\) at a finite adelic point \(b\), as a smooth
function on \(G(F_\infty)\). `adelicSliceOperatorValue` sends \(L\) to the function
whose value at the point with infinite part \(y\) and finite part \(b\) is
\(L(\text{slice}_b f)(y)\) (`adelicSliceOperatorValue_pair`).

## Statements

- `isAdelicSmoothFunction_adelicSliceOperatorValue`: for every \(L\), the value function
  is again smooth, with the same open finite level as \(f\).
- `isInfiniteSubgroupFiniteFunction_adelicSliceOperatorValue`: let \(K_\infty\) be a
  subgroup of \(G(F_\infty)\), and let \(f\) have finite type under right translation by
  \(K_\infty\). Suppose finitely many operators \(L_i\) and coefficients \(c_i(k)\) satisfy
  \(R(k)\,L(\text{slice}_b f) = \sum_i c_i(k)\,L_i(R(k)\,\text{slice}_b f)\) for all
  \(k \in K_\infty\) and all \(b\). Then the value function of \(L\) has finite type under
  \(K_\infty\).
- `isCenterFiniteFunction_adelicSliceOperatorValue`: if \(L\) commutes with the action of
  every element of the centre of the enveloping algebra and \(f\) is annihilated by an
  ideal of finite codimension in the centre, then so is the value function of \(L\).
- `adelicSliceOperatorValue_leftCovariance`: if \(L\) commutes with left translation by
  \(G(F_\infty)\) and \(f(ax) = c\,f(x)\) for all \(x\), then the value function of \(L\)
  satisfies the same identity.
- `IsAutomorphicFunctionOn.envelopingSliceOperator`: let \(\Gamma\) be any subgroup of
  \(G(\mathbb A)\) and \(K_\infty\) a subgroup of \(G(F_\infty)\). If \(f\) is automorphic
  on \(\Gamma\backslash G(\mathbb A)\) for \(K_\infty\) and a matrix embedding \(\rho\)
  (`IsAutomorphicFunctionOn`), and \(f\) has uniform moderate growth
  (`HasUniformModerateGrowthFunction`), then for every element \(a\) of the enveloping
  algebra, the right derivative of \(f\) by \(a\) on its slices is automorphic in the
  same sense.

## Proof

The slices of \(f\) are constant along cosets of its open finite level, so the value
function inherits that level and its continuity (`continuous_evaluatePlotSmoothSlices`).
Its slices are images under \(L\) of smooth slices.

For finite type, evaluation of slice families is injective and linear. The span of the
\(K_\infty\)-translates of the slice family of \(f\) is therefore finite-dimensional,
because its image is the span of the translates of \(f\). The translates of the value
function lie in the sum of the images of this span under the finitely many operators
\(L_i\).

For the centre, \(z\,L(\text{slice}_b f) = L(z\,\text{slice}_b f) = 0\) for every \(z\)
in the annihilating ideal. For left covariance, multiplying on the left by \(a\) changes
the finite slice to the one at the finite part of \(a\) times \(b\) and translates the
archimedean argument by the infinite part of \(a\). The covariance of \(f\) identifies
that slice with \(c\) times the original one.

For automorphy under an enveloping element \(a\), the right derivative commutes with
left translations (`plotSmoothEnvelopingAction_leftTranslation`), which gives
\(\Gamma\)-invariance. It commutes with the centre, and its right translates expand by
`adelicEnvelopingConjugation_expansion` into finitely many fixed derivatives with
coefficients. The growth bound comes from the uniform moderate growth of \(f\) applied
to \(a\).
