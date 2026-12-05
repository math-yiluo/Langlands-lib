# The `K`-finite vectors of a representation on a normed space as a `(𝔤, K)`-module

Module `Langlands.Representation.Archimedean.ContinuousFiniteVectorsGKModule` (namespace
`Langlands.Archimedean`). For a representation of a group `K` by continuous operators on a
complex normed space `X`, it takes the subspace `X_K` of `K`-finite vectors with the restricted
action. It proves that `X_K`, with a given Lie algebra action, satisfies the conditions of the
Library's `HarishChandraPair.IsGKModule` if three sufficient conditions hold. The orbit maps
`k ↦ α(k) x` are continuous. The Lie algebra action is the derivative, in the norm of `X`, along
the tangent curves of the pair data. It is compatible with `Ad`. The theorem takes the Lie algebra
action on all of `X_K` as a hypothesis. It does not prove that `K`-finite vectors are
differentiable, and it does not claim that its hypotheses are necessary.

## Setting

- `K` is a group and `X` a complex normed space (`NormedAddCommGroup X`, `NormedSpace ℂ X`); no
  completeness of `X` is assumed.
- `α : K →* (X →L[ℂ] X)` is a representation by continuous complex-linear operators.
- For the main theorem, `K` carries a topology (no topological group structure is used),
  `L` is a complex Lie algebra, and `P : HarishChandraPair K L` is pair data: `𝔨 ⊆ L`, a real
  form, the action `P.ad` of `K` on `L`, and the tangent relation `P.IsTangent γ Y` between curves
  `γ : ℝ → K` and elements `Y ∈ L`. No compatibility (`HarishChandraPair.IsCompatible`) is
  assumed.

## Statements

- `continuousFinite α`: the subrepresentation `FiniteVectors.subrepresentation` of the underlying
  linear representation `k ↦ α(k)`, that is, the vectors `x` whose orbit span
  `span {α(k) x | k ∈ K}` is finite-dimensional (`FiniteVectors.IsFiniteVector`), with the
  restricted action. Its carrier `X_K` carries the subspace topology of the norm of `X`.
- `isFiniteVector_continuousFinite`: every `v ∈ X_K` is `K`-finite for the restricted
  representation on `X_K`, i.e. its orbit span inside `X_K` is finite-dimensional.
- `finiteOrbitSpan v`: the orbit span of `v ∈ X_K` inside `X_K`.
  `isClosed_finiteOrbitSpan`: it is closed in `X_K` (a finite-dimensional subspace of a normed
  space).
- `finiteOrbitFunctional v ℓ`: for an arbitrary linear functional `ℓ : X_K →ₗ[ℂ] ℂ`, not
  assumed continuous, its restriction to `finiteOrbitSpan v` as a continuous linear functional
  (every linear functional on a finite-dimensional normed space is continuous).
- `finiteOrbitCurve v k`: the vector `α(k) v` as an element of `finiteOrbitSpan v`
  (`finiteOrbitCurve_coe`). `continuous_finiteOrbitCurve`: if `k ↦ α(k) x` is continuous for every
  `x ∈ X`, then `k ↦ finiteOrbitCurve v k` is continuous.
- `HarishChandraPair.isGKModule_continuousFinite` (**main theorem**): assume
  - `hcont`: `k ↦ α(k) x` is continuous for every `x ∈ X`;
  - `π : L →ₗ⁅ℂ⁆ Module.End ℂ X_K` is a Lie algebra homomorphism;
  - `hderiv`: for every curve `γ` and every `Y` with `P.IsTangent γ Y`, and every `v ∈ X_K`, the
    function `t ↦ α(γ(t)) v` from `ℝ` to `X` has derivative `π(Y) v` at `0` (`HasDerivAt` in the
    norm of `X`);
  - `had`: `α(k) (π(Y) v) = π(Ad(k) Y) (α(k) v)` for all `k`, `Y`, `v`.

  Then `P.IsGKModule (continuousFinite α).toRepresentation π`: every vector of `X_K` is
  `K`-finite; for every `v ∈ X_K` and every linear functional `ℓ` on `X_K`, the function
  `k ↦ ℓ(α(k) v)` is continuous and, along every tangent curve `γ` of `Y`, `t ↦ ℓ(α(γ(t)) v)` has
  derivative `ℓ(π(Y) v)` at `0`; and the `Ad`-compatibility holds.

The conditions of `IsGKModule` quantify over all linear functionals on `X_K`, continuous or not,
while `hcont` and `hderiv` are statements in the norm of `X`. The theorem bridges the two.

## Proof

- `K`-finiteness in `X_K`: the inclusion `X_K → X` is injective and intertwining, and by
  `FiniteVectors.map_orbitSpan` it maps the orbit span of `v` in `X_K` onto the orbit span of `v`
  in `X`, which is finite-dimensional by definition of `X_K`.
- Continuity: `ℓ(α(k) v) = finiteOrbitFunctional v ℓ (finiteOrbitCurve v k)`. The curve is
  continuous by `hcont`, because the topologies of `X_K` and of the orbit span are subspace
  topologies, and the functional is continuous.
- Derivative: by `hderiv`, the slopes `t⁻¹ (α(γ(t)) v - α(γ(0)) v)` converge to `π(Y) v` as
  `t → 0`, `t ≠ 0`, in `X` and hence in `X_K`. The slopes lie in the orbit span of `v`, which is
  closed, so `π(Y) v` lies in it too. The same slopes, read in the orbit span, show that
  `t ↦ finiteOrbitCurve v (γ(t))` has derivative `π(Y) v` at `0` in the orbit span. Composing
  with the continuous linear functional `finiteOrbitFunctional v ℓ`, viewed as a real-linear
  map, gives the derivative `ℓ(π(Y) v)` by the chain rule (`HasFDerivAt.comp_hasDerivAt`).
- `Ad`-compatibility: `had`, read as an equality in `X_K`.

## Provenance

This is derived content. Knapp and Vogan, *Cohomological Induction and Unitary
Representations* (Princeton, 1995), Introduction, §1, printed p. 5, observe for a continuous
representation of a semisimple group `G` on a Banach space, with `K` a maximal compact subgroup,
that the `K`-finite smooth vectors form a `U(𝔤)`-submodule of the smooth vectors, and call this space with its `U(𝔤)` and `K` structures
the underlying `(𝔤, K)` module. The present module supplies the step needed to read such a space
as a `(𝔤, K)`-module in the sense of the Library's `HarishChandraPair.IsGKModule`. It assumes the
Lie algebra action on the `K`-finite vectors and its derivative property in the norm of `X`. The
finite dimension of orbit spans then turns norm continuity and norm derivatives into the
conditions of `IsGKModule` for all linear functionals. The argument uses only the closedness of
finite-dimensional subspaces and the continuity of linear functionals on them.
