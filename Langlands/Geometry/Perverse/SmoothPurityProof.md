# Purity on a smooth scheme and its proper direct images

`Langlands.Geometry.Perverse.smoothPurity` proves
[`SmoothPurityStatement`](SmoothPurity.md). The two bounds defining
`WeilPure` use the same embedding of the coefficient field into $\mathbb C$.

## Lisse sheaves

For a punctually pure lisse Weil sheaf $P$ of weight $w$ on a smooth
scheme of pure dimension $d$, `weilPure_of_lisse` first uses the comparison
of mixedness on sheaves with mixedness on complexes concentrated in degree
zero, `WeilComplex.isMixedOfWeightsAtMost_toComplex_iff`. Punctual purity
gives a filtration with a single quotient of weight $w$, hence the upper
bound $w$.

For the other bound,
`WeilComplex.nonempty_verdierDual_toComplex_iso_of_isLisse` identifies
$D(P)$ with $(P^\vee\otimes\overline{\mathbb Q}_\ell(d))[2d]$.
The lisse dual $P^\vee$ is punctually pure of weight $-w$.
`WeilSheaf.IsPunctuallyPureOfWeight.tateTwist` applied to the constant
sheaf of weight zero gives weight $-2d$ for its twist by $d$. By
`WeilSheaf.IsPunctuallyPureOfWeight.tensorObj` the tensor product is
punctually pure of weight $-w-2d$, giving that upper bound in degree
zero. Shifting by $2d$ raises this bound to $-w$. Transport along the
isomorphism gives precisely the upper bound on the Verdier dual required
by `WeilWeightGE`.

## Arithmetic coefficients

`WeilComplex.finiteBaseNativeDescentUnitIso` identifies the Weil realization
of the arithmetic tensor unit with the constant Weil sheaf in degree zero.
This sheaf is lisse and punctually pure of weight zero. After transporting
the preceding purity result along the inverse isomorphism, we obtain
`ArithmeticPure` at weight zero on the source. For each proper $f:X\to Y$,
[`arithmeticWeights`](ArithmeticWeightsProof.md) supplies both the proof
of `PushStable` and preservation of purity at this weight for $Rf_*$.
Smoothness is used only on the source. The conclusion concerns the complex as a whole, and
does not assert punctual purity for each ordinary direct image sheaf.
