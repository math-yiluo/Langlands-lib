# Continuous finite models from changes of stalk coefficients

The theorem `isContinuousFiniteModelStalk_of_coefficientChangeStalk` uses
three complexes `C₀`, `C₁`, `C` on the strict special fibre, with two coefficient
comparisons to reach the complex with rational coefficients. It assumes
finite generation of the cohomology of the integral stalk and the spanning
property `CoefficientChangeStalkSpans` for the composite map on cohomology.
It also assumes open integral orbit congruence classes and the action laws
on the rational stalk complex.

The two maps `coefficientChangeStalk` are semilinear. Their equivariance
uses the two equations on the action maps on the special fibre. Passing the
unit and composition laws through the cohomology functor gives the
corresponding laws on the stalk module. The arithmetic Galois group is a
compact topological group. The module applies the criterion of
`ContinuousFiniteModelCriterion` to the composite of the two maps, with
the supplied bound on the norms of the integral scalars.

`isOpen_pointStalk_congruence_of_isIso_reduction` gives the open congruence
classes at exponent `m`. The comparison with the reduced complex induces
an equivariant map on cohomology with kernel `ℓᵐ` times the integral cohomology
by `PointStalkReductionKernel`. The fibre of the reduced orbit map at the
image of `w` is the desired congruence class for the orbit of `v`.
