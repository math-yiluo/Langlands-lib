# Orbit measures from the exponential chart and quotient measures (proof)

The module `Langlands.Endoscopy.Nonstandard.OrbitMeasuresReductionProof` proves
`Langlands.Endoscopy.Nonstandard.OrbitMeasuresReductionStatement` (module
`Langlands.Endoscopy.Nonstandard.OrbitMeasuresReduction`) as the theorem
`Langlands.Endoscopy.Nonstandard.orbitMeasuresReduction`.

## Auxiliary lemmas

In the namespace `OrbitMeasuresReductionProof`, for a group scheme `G` over a
nonarchimedean local field `F`, affine and locally of finite type:

- `stabilizer_comm`: if `x` is regular (`RationalLie.RegularTorus x`), any two
  elements of the stabilizer of `x` in the rational points commute. The regularity
  data give a maximal torus `t : S → G` that represents the scheme centralizer of
  `x`. Then `RationalLie.stabilizerStatement` gives a topological group isomorphism
  `f` from the rational points of the commutative group scheme `S` onto the
  stabilizer. The identity `a * b = b * a` is checked after applying the injective
  map `f.symm`.
- `stabilizer_right`: for regular `x`, every left-invariant measure on the
  stabilizer is right-invariant. Right translation by `y` equals left translation
  by `y` by `stabilizer_comm`, and `map_mul_left_eq_self` applies.
- `stabilizer_haar`: the stabilizer of any point carries a Haar measure. The
  stabilizer is closed (`RationalLie.stabilizerStatement`) in the locally compact
  group of rational points (`rationalPoint_locallyCompactSpace`), so it is locally
  compact, and `Measure.haar` exists.

## The theorem

Take the premises `hReps : LieKernel.ToralRepsStatement`,
`hExp : LieKernel.CartanExponentialExistsStatement.{0}` and
`hDesc : ReductiveDescentStatement.{0}`. Fix `A`, `dg`, a regular toral point `X`
and `Y ∈ stableToralClass A.pin X`.

1. `Y` is regular: `(hReps A X hX).1 Y hY`.
2. `A.group` is connected reductive: `hDesc` applied to
   `A.pin.isConnectedReductive`, the connected reductivity of the base change to
   `K` recorded by the pinning.
3. For a prescribed additive Haar measure `dV` on `centralizerLie A Y`, the second
   clause of `hExp A.group Y` gives a Haar measure `dt` on the stabilizer with
   `LieKernel.CartanExponential A.group Y dV dt`. This proposition unfolds to
   `ExponentialMeasures A Y dV dt`: `LieKernel.Cartan A.group Y` and
   `centralizerLie A Y` are the same submodule, and the topologies and measurable
   structures on the rational points and the Lie algebra used by the two modules
   agree definitionally. `stabilizer_right` makes `dt` right-invariant, and
   `Weighted.RationalLie.quotient_exists`, applied with the connected reductivity
   from step 2, gives a quotient measure `dq` compatible with `dg` and `dt`. These
   data form an element `m : OrbitMeasures dg Y` with `m.dV = dV`.
4. For the nonemptiness clause, `stabilizer_haar` gives a Haar measure on the
   stabilizer. The first clause of `hExp A.group Y` gives an additive Haar measure
   `dV` related to it, and step 3 applied to `dV` gives orbit measures.
