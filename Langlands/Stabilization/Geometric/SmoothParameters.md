# Choosing local parameters on a smooth affine scheme

`Langlands.Global.UniformlyIntegralPoints.exists_parameters_of_smooth_connected`
is an internal consequence of the Library's spreading and integral lifting
results. Let \(X\) be smooth, affine and geometrically connected over a
number field \(F\). At every finite place \(v\), assume that points
satisfying a prescribed condition \(D_v\) meet every nonempty open subset
of \(X(F_v)\) in the topology of evaluation of regular functions.
Then outside a finite set \(S\) one can choose \(t_v \in X(F_v)\)
satisfying \(D_v\) such that, for every regular function \(a\) on \(X\),
\(a(t_v)\) is integral for almost all \(v\). The further exceptional
places may depend on \(a\).

## An affine model

The proof starts with `exists_numberFieldSmoothConnectedModel`. Since
the generic fibre is affine, `AffineLimit.exists_isAffine_level` applied
to the filtered system of rings of S-integers gives an enlargement at
which the model is affine. Pullback symmetry puts the generic fibre and
the enlarged model in the order used by the limit theorem. A further
enlargement to `numberFieldPrincipalLevelAbove` makes the base ring of
finite type over the integers. Base change preserves affineness,
smoothness and geometric connectedness. The two generic fibre
identifications compose with the original one.

## Integral lifts and approximation

Apply `numberFieldComponentAlmostAllIntegralPointLifts` with
`uniformLangWeil` to the structure map of that model, taking the base to
be the spectrum of the ring of S-integers. Lifting the canonical point of
the base gives a point over the adic completion integers outside one
further finite set. Changing rings along the inverse of
`FiniteCompletion.canonicalIntegersEquiv` gives a point over the canonical
valuation integers.

The resulting `parameterSet` is nonempty and open. Choose a point there
satisfying the dense condition at each remaining place. The estimate
`uniform_parameterSet` gives the assertion about each regular function.
