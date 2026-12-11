# The cyclic action preserves the hyperspecial subgroup

For an unramified similitude datum `D` over a characteristic-zero nonarchimedean local field
`F`, this module proves `action_mem_K`: the action `D.action` of the cyclic generator on the
upper similitude group maps the hyperspecial subgroup `D.upper.K` into itself. This is the
hypothesis on the twisting endomorphism needed to compute twisted constant terms of
spherical functions in the module
`Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ConstantTerm`.

## The extended coefficients over the base field

- `upperScalarHom`: the ring homomorphism `F → D.upper.M`, the scalars of the upper model
  composed with the algebra map `F → L` of the unramified algebra;
  `continuous_upperScalarHom`: it is continuous (`continuous_componentAlgebraMap` and the
  closed embedding `D.upper.scalar_closedEmbedding`).
- `componentAlgebra k`: each component field `B k` of the extended coefficients becomes an
  `F`-algebra through `upperScalarHom`. With these local instances (section
  `ComponentAlgebra`):
  - `algebraMap_upper`: the algebra map `F → D.upper.M` is `upperScalarHom`.
  - `finite_upper`: `D.upper.M` is finite-dimensional over `F`. The tensor coordinates
    `L ⊗_F M_F ≃ D.upper.M` are `F`-linear, and `L` and the coefficient algebra `M_F` of the
    base model (of dimension two, `D.quadratic`) are finite-dimensional.
  - `finite_component`, `continuousSMul_component`: each component field is
    finite-dimensional over `F`, with continuous scalar multiplication.
  - `isModuleTopology_upper`: the product topology on `D.upper.M` is the module topology
    over `F`, since each component field is a finite-dimensional Hausdorff topological
    vector space over the complete nontrivially normed field `F`
    (`isModuleTopologyOfFiniteDimensional`).
  - `coefficientActionLinear`: the generator `D.coefficientAction` is `F`-linear, because it
    fixes the scalars of `F` (`coefficientAction_scalar`, and the generator of `L` is an
    `F`-algebra automorphism).

## Integrality

- `continuous_coefficientAction`: the generator is continuous, as a linear map between
  module topologies (`IsModuleTopology.continuous_of_linearMap`).
- `coefficientAction_mem_integers`: the generator maps extended coefficients with integral
  components to extended coefficients with integral components. In a product of local
  fields, an element has integral components exactly when its powers lie in a compact set
  (`HasCompactPowers.pi_iff`, `HasCompactPowers.iff_mem_integers`), and a continuous
  multiplicative map preserves this property (`HasCompactPowers.map`).
- `ambientAction_mem_order`: the action on ambient matrix units, which acts entrywise
  through the generator (`ambientAction_pow_apply`), preserves integral matrices.
- `action_mem_K`: an element of `D.upper.K` has integral matrix and integral inverse matrix;
  the matrix of `D.action g` is the ambient action on the matrix of `g`
  (`action_matrixUnit`), and the inverse is handled by `map_inv`.
