# Ordinary transfer factors at regular semisimple reductions

For a vector \(x\) in the prescribed hyperspecial Lie lattice of a model
\(M\), `RegularReduction M x hx` applies `LieKernel.Regular` to the actual
reduction of \(x\) in the special Lie algebra. As on the generic fibre, this
requires a nonzero determinant on the quotient by the adjoint kernel and
a maximal torus representing the full Lie-element centralizer.

`discriminantFactor_of_regularReduction` proves that if \(M\) is reductive,
\(x\) is regular on the generic fibre and its reduction is regular, then
\(\mathrm{lieDiscriminantFactor}(F,x)=1\).

## Centralizer calculation

By `RegularGeneric.elementCentralizerLie_eq_ker`, the Lie centralizer
is the kernel of the adjoint. When a torus represents the centralizer,
`SubgroupFunctor.lie_eq_range` identifies this submodule with the image
of the torus Lie algebra, and `Lie.targetMapLinear_injective` gives
equality of dimensions. Apply this to the generic and special centralizers.
Both tori are maximal, so `IntegralModel.maximalTorus_lieDimension_eq`
gives equality of their Lie dimensions independently of how they are
embedded. This proves `lieCentralizerDimension_eq_of_regularReduction`.
The nonzero special discriminant then gives the claim by
`hyperspecial_factor_eq_one_iff_dimension`.

## Application to the normalization

Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §4.7, uses the
value one on matching pairs with integral ambient element of regular
semisimple reduction. `factor_of_regularReduction` derives this value
from `OrdinaryGeometry` and the unit-discriminant normalization in
`OrdinaryUnitStatement`. For a matching pair \((y,x)\) take a diagram
from the image clause in `OrdinaryGeometry`. Its ambient chart gives
regularity of \(x\), so the preceding calculation makes the normalization
applicable to this very pair.

The argument is conditional on the unit-discriminant normalization.
It does not construct the factor or prove the converse that unit
discriminant forces regular reduction.
