# Pairs `(𝔤, K)`, `(𝔤, K)`-modules and their relative cohomology

Module `Langlands.Representation.Archimedean.HarishChandraPair`.

This module gives the notions of `(𝔤, K)`-module, unitarizability and relative Lie algebra
cohomology `H^q(𝔤, K; V)` for an arbitrary pair `(𝔤, K)`. The Library's
`IsSpecialUnitaryGKModule` (for `SU(p, q)`) and `IsRealGKModule` / `IsComplexGKModule` (for
`GL_n(ℝ)` and `GL_n(ℂ)`) state these conditions for one group at a time. Here the group is a
parameter. The cohomology uses the Library's relative cochains and Chevalley–Eilenberg
differential (`RelativeLieCohomology`).

The group `K` is an abstract group, and a group carries no Lie group structure. The module
therefore separates two things:

- the structure `HarishChandraPair K L`, the *data* of a pair, in which a relation
  `IsTangent` stands for the Lie group structure of `K`;
- the predicate `HarishChandraPair.IsCompatible`, formal conditions that these data satisfy
  when they come from a Lie group. They are necessary but not sufficient for that.

The definitions `IsGKModule`, `IsUnitarizable`, `cochains` and `cohomology` make sense for any
pair data. Their classical meanings, recalled below with the sources, need hypotheses on the
data, and each section says which ones. Some statements need only compatibility. The comparison
with Knapp–Vogan's `(𝔤, K)`-modules needs *geometric* data, defined below, in which `𝔨` is
the complexification of the whole Lie algebra of `K` and the supplied tangent curves are
genuine, with tangent vectors spanning `𝔨`.

## Sources

- A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*,
  Princeton Mathematical Series 45, 1995 (literature id `knapp-vogan-1995-cohomological-induction`;
  PDF page = printed page + 22):
  - (1.64), printed p. 67: pairs `(𝔤, K)`;
  - (1.86), printed p. 75: `(𝔤, K)`-modules;
  - (0.5), printed p. 6: invariant Hermitian forms and infinitesimal unitarity;
  - (2.127a), printed pp. 164–165: the complex `Hom_K(Λ^q 𝔭, V)` with `𝔤 = 𝔨 ⊕ 𝔭`, `𝔭` an
    `Ad(K)`-stable complement, which computes relative Lie algebra cohomology.
- D. A. Vogan and G. J. Zuckerman, *Unitary representations with non-zero cohomology*,
  Compositio Math. 53 (1984), Definition 3.1, printed p. 63 (literature id
  `vogan-zuckerman-1984-unitary-nonzero-cohomology`): relative Lie algebra cohomology.
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, 2024,
  Definition 4.4.6, printed pp. 115–116: `(𝔤, K)`-modules for real reductive groups (literature
  id `getz-hahn-2024-automorphic-representations`), with the authors' errata of October 2026,
  Chapter 4 §4.4 (literature id `getz-hahn-2024-errata-2026-10`): the finite-dimensional
  `K`-invariant summands are continuous representations.

## Definitions

### `HarishChandraPair K L`

Knapp–Vogan (1.64) defines a pair `(𝔤, K)` as a finite-dimensional complex Lie algebra `𝔤` and
a compact Lie group `K` with (i) the complexified Lie algebra `𝔨` of `K` a subalgebra of `𝔤`,
(ii) an action of `K` on `𝔤` by automorphisms `Ad(k)` extending the adjoint action on `𝔨`, and
(iii) the differential of `Ad` equal to `ad` on `𝔨`. The structure records the data:

- `kAlgebra : LieSubalgebra ℂ L`, the complexified Lie algebra `𝔨`;
- `realForm : Set L`, a subset `𝔤₀ ⊆ 𝔤`: the Lie algebra of the real group. It is used only
  for unitarizability;
- `ad : Representation ℂ K L` with `ad_lie` (each `Ad(k)` is a Lie algebra automorphism) and
  `ad_mem_kAlgebra` (each `Ad(k)` preserves `𝔨`);
- `IsTangent : (ℝ → K) → L → Prop`: `IsTangent γ X` says that the curve `γ` in `K` passes
  through `1` at `0` with tangent vector `X ∈ 𝔤`. For a matrix group, for example,
  `IsTangent γ X` says that `γ(0) = 1` and that the entries of `γ` are differentiable at `0`
  with derivative matrix `X`.

The only laws among the fields are the two algebraic ones, `ad_lie` and `ad_mem_kAlgebra`.
The fields `realForm` and `IsTangent` are unconstrained: the structure admits, for example,
the empty tangent relation and the empty set `𝔤₀`, for which the derivative condition of
`IsGKModule` and the skewness condition of `IsUnitarizable` are vacuous. The conditions that
exclude this are those of `IsCompatible`.

`K` need not be compact. For a reductive group whose centre has a split part, such as a group
of unitary similitudes, the group `K_∞` of a Shimura datum (the centralizer of `h`) contains
the real points of the centre and is not compact. The `(𝔤, K_∞)`-cohomology of Matsushima's
formula for the Shimura variety uses this `K_∞`.

### `HarishChandraPair.IsCompatible P`

A `Prop`-valued structure with the following fields. They are formal conditions that hold when
`𝔤` is finite-dimensional, `K` is a Lie group with complexified Lie algebra `𝔨`, `𝔤₀` is a real
form of `𝔤` that contains the Lie algebra of `K` and is stable under `Ad`, `Ad` is continuous
with the properties (ii) and (iii) of Knapp–Vogan (1.64), and `IsTangent γ X` holds exactly
when `γ` is a curve in `K` differentiable at `0` with `γ(0) = 1` and `γ'(0) = X` (the full
genuine tangent relation; see *Geometric data* below for smaller relations and for the role of
finite dimension). Conditions 4–6 with the `𝔨` part of 3 express (i)–(iii) of Knapp–Vogan
(1.64). Conditions 1, 2 and the `𝔤₀` part of 3 concern the real form, which infinitesimal
unitarity (0.5) uses and which a pair in the sense of (1.64) need not have; they hold in the
situation of Knapp–Vogan (1.65), a real Lie group `G` with Lie algebra `𝔤₀` and complexified
Lie algebra `𝔤` that contains `K`, with `Ad` and `𝔨` defined by `G`.

1. `𝔤₀` is a real Lie subalgebra of `𝔤` whose complexification is `𝔤`:
   `zero_mem_realForm`, `add_mem_realForm`, `smul_mem_realForm` (real multiples),
   `lie_mem_realForm`; `span_realForm` (`𝔤₀` spans `𝔤` over `ℂ`);
   `eq_zero_of_I_smul_mem_realForm` (`X ∈ 𝔤₀` and `i X ∈ 𝔤₀` only for `X = 0`). The last two
   say that `𝔤₀ ⊗_ℝ ℂ → 𝔤` is bijective.
2. `ad_mem_realForm`: every `Ad(k)` preserves `𝔤₀`.
3. `tangent_zero`, `tangent_mem_kAlgebra`, `tangent_mem_realForm`: a tangent curve passes
   through `1` at `0`, and its tangent vector lies in `𝔨 ∩ 𝔤₀`.
4. `kAlgebra_le_span_tangent`: every element of `𝔨` is a complex linear combination of
   tangent vectors. With 3, `𝔨` is the complex span of the tangent vectors
   (`IsCompatible.span_tangent`): this is (i), `𝔨` is the complexification of the Lie algebra
   of `K`.
5. `tangent_conj`: if `γ` has tangent vector `X`, then `t ↦ k γ(t) k⁻¹` has tangent vector
   `Ad(k) X`. This is (ii): on the Lie algebra of `K`, `Ad(k)` is the adjoint action of `K`.
6. `hasDerivAt_ad`: if `γ` has tangent vector `X`, then for every `Y ∈ 𝔤` and every linear
   functional `ℓ` on `𝔤`, the function `t ↦ ℓ(Ad(γ(t)) Y)` has derivative `ℓ([X, Y])` at
   `0`. This is (iii).

The conditions constrain the tangent relation but cannot say that it is the tangent relation
of a Lie group structure on `K`, which the abstract group does not have: an instance of the
structure gives `IsTangent` its meaning. The data with `K = (ℝ, +)`, `𝔤 = 𝔨 = ℂ` and the empty
tangent relation are not compatible, by 4. Compatible data need not be genuine, however. Take
`K = U(1)` with its usual topology, `𝔤 = 𝔨 = ℂ` abelian, `𝔤₀ = iℝ`, `Ad` trivial, and the
tangent relation that relates only the constant curve at `1` to the vector `i`. Conditions 1–6
hold: `i` spans `𝔨`, conjugation fixes the constant curve, and both the derivative of `Ad` and
the bracket vanish. In the circle group, the constant curve has tangent vector `0`.

**Geometric data.** Call the pair data *geometric* if

- (G0) `𝔤` is finite-dimensional, with its canonical topology as a complex vector space;
- (G1) `K` is a Lie group with its Lie group topology, and an injective homomorphism of real Lie
  algebras `ι` from the Lie algebra `𝔨₀` of `K` into `𝔤₀` is given whose complex span is `𝔨`.
  Since `𝔤₀` is a real form of `𝔤` (G2), `𝔨` is then the complexification of the *whole* Lie
  algebra of `K`, embedded in `𝔤`, as in (1.64)(i);
- (G2) `𝔤₀` is a real form of `𝔤` (condition 1 above) and `Ad` preserves `𝔤₀`;
- (G3) `Ad : K → GL(𝔤)` is continuous, hence smooth, extends the adjoint action of `K`
  (`Ad(k) ι(Y) = ι(Ad(k) Y)` for `Y ∈ 𝔨₀`), and its differential is the bracket:
  `Ad(exp(tY)) Z` has derivative `[ι(Y), Z]` at `t = 0`, as in (1.64)(ii)–(iii);
- (G4) `IsTangent γ X` holds only for curves `γ` that are differentiable at `0` with
  `γ(0) = 1` and `X = ι(γ'(0))`, and the vectors `X` so obtained span `𝔨` over `ℂ`.

Apart from compactness of `K`, (G0)–(G3) say that `(𝔤, K)` with `Ad` is a pair in the sense
of (1.64) whose real form `𝔤₀` is stable under `Ad`; (1.64) starts from a finite-dimensional
`𝔤`. By (G1), the genuine tangent vectors of (G4) span the complexification of the whole Lie
algebra of `K`. This is needed: take
`K = U(1)` with its usual topology, `𝔤 = ℂ` abelian, `𝔤₀ = iℝ` containing the Lie algebra
`iℝ` of `K`, `𝔨 = 0`, `Ad` trivial, and the relation that relates only the constant curve at
`1` to the vector `0`. These data satisfy (G0), (G2)–(G4) and conditions 1–6, but `𝔨 = 0` is
not the complexification of the Lie algebra of `K`, and (G1) fails.

Geometric data are compatible when the tangent relation is closed under conjugation by `K`:
for example, when `IsTangent γ X` holds for *every* curve `γ` differentiable at `0` with
`γ(0) = 1` and `X = ι(γ'(0))`, or for a conjugation-closed family of such curves whose tangent
vectors span `𝔨`. Indeed, conditions 1–4 follow from (G1), (G2) and (G4); for 5, the curve
`t ↦ k γ(t) k⁻¹` has genuine tangent vector `Ad(k) γ'(0)`, and `ι(Ad(k) γ'(0)) = Ad(k) ι(γ'(0))`
by (G3); for 6, `t ↦ Ad(γ(t)) Y` is differentiable at `0` with derivative `[X, Y]`, by the chain
rule for the smooth map `Ad` and (G3), and so is `t ↦ ℓ(Ad(γ(t)) Y)` for every linear functional
`ℓ`, because every linear functional on the finite-dimensional space `𝔤` is continuous (G0).
Condition 6 tests every linear functional, continuous or not, so this step needs (G0). Take the
complex Banach Lie algebra `𝔤 = ℂA ⋉ ℓ¹(ℕ, ℂ)`, with `ℓ¹` abelian and `[A, v] = S v` for the
unilateral shift `S`, its real coefficient form as `𝔤₀`, `K = (ℝ, +)` with Lie algebra embedded
by `r ↦ r A`, `𝔨 = ℂA`, `Ad(t)(aA + v) = aA + exp(tS) v`, and the full genuine tangent relation.
`Ad` is smooth in the operator norm, and (G1)–(G4) hold apart from finite dimension. Choose
distinct nonzero `t_j → 0`. The vectors `e₀`, `e₁` and `exp(t_j S) e₀` are linearly independent,
so some linear functional `ℓ` vanishes on `e₀` and `e₁` and equals `1` on every
`exp(t_j S) e₀`. Then `t ↦ ℓ(Ad(t) e₀)` is not continuous at `0`, and condition 6 fails.

In the situation of Knapp–Vogan (1.65), a real Lie group `G` containing `K` with Lie algebra
`𝔤₀`, and with `Ad` and `𝔨` defined by `G`, the data with the full genuine tangent relation are
geometric and compatible. Without closure under conjugation, geometric data need not be
compatible: for `G = K = O(2)` with rotation generator `J`, `𝔤₀ = ℝJ` and `𝔤 = 𝔨 = ℂJ`, relate
only the curve `t ↦ exp(tJ)` to `J`. This genuine curve spans `𝔨`, but for a reflection `r`
the conjugate curve `t ↦ exp(−tJ)`, with tangent vector `Ad(r) J = −J`, is not related, so
condition 5 fails. The definitions below assume neither compatible nor geometric data.

### `HarishChandraPair.IsGKModule P ρ π`

For `ρ : Representation ℂ K V` and a complex Lie algebra representation
`π : L →ₗ⁅ℂ⁆ Module.End ℂ V`, with `K` a topological group:

1. every vector is `K`-finite: its orbit spans a finite-dimensional subspace
   (`FiniteVectors.IsFiniteVector`);
2. for every vector `v` and every linear functional `ℓ`, `k ↦ ℓ(ρ(k) v)` is continuous;
3. for every curve `γ` through `1` with tangent vector `X` (`P.IsTangent γ X`), every `v` and
   every `ℓ`, the function `t ↦ ℓ(ρ(γ(t)) v)` has derivative `ℓ(π(X) v)` at `t = 0`;
4. `ρ(k) π(X) v = π(Ad(k) X) ρ(k) v`.

Condition 3 is tested only along the curves that `P` relates to a tangent vector, and both
sides are linear in `X`. As in the Library's `IsSpecialUnitaryGKModule`, the derivative of the
`K`-action is taken through matrix coefficients.

*Geometric data.* Let the data be geometric. By condition 2, `K` acts continuously on each
finite-dimensional `K`-stable subspace `U` of `V`. A continuous homomorphism from a Lie group to
`GL(U)` is smooth, so the action on `U` has a differential `dρ_U`, a complex linear map on the
complexified Lie algebra `𝔨` of `K` (G1). Along a genuine tangent curve `γ` with
`ι(γ'(0)) = X`, the derivative of `t ↦ ℓ(ρ(γ(t)) v)` at `0` is `ℓ(dρ_U(X) v)`, so condition 3
says that `dρ_U(X) = π(X)` on `U`. By (G4) these `X` span `𝔨`, which by (G1) is the
complexification of the whole Lie algebra of `K`, so the differential of the `K`-action is `π`
on all of `𝔨`. If moreover `K` is compact, `(𝔤, K)` is a pair in the sense of (1.64)
(G0, G1, G3), and 1–4 are the conditions (i)–(iii) of Knapp–Vogan (1.86).
Condition (iii) there is stated for `u ∈ U(𝔤)`, and it is equivalent to its case `u = X ∈ 𝔤`.
Knapp–Vogan state (1.86) only for compact `K`.
For non-compact `K`, such as the group `K_∞` of a group of unitary similitudes, 1–4 are the same
conditions for the given group.

*Compatibility is not enough.* On the compatible data on `U(1)` above, let `ρ(k) v = k v` on
`V = ℂ` and `π = 0`. Conditions 1–4 hold, since the only supplied curve is constant. The genuine
differential of `ρ` multiplies by `i` on the tangent vector `i`, so `ρ` is not a `(𝔤, K)`-module
in the sense of (1.86) with this `π`. For pair data with a smaller tangent relation,
condition 3 is weaker still; for the empty relation it is vacuous.

*Getz–Hahn.* Definition 4.4.6 of Getz–Hahn (printed pp. 115–116, with `K` a maximal compact
subgroup) has three conditions. Its (a) asks that `V` be a countable algebraic direct sum of
finite-dimensional `K`-invariant subspaces, and the authors' errata (October 2026, Chapter 4
§4.4) add that each of these subspaces is a continuous representation of `K`. Its (b)
differentiates along `exp(tX)` for `X` in the Lie algebra of `K`, and its (c) is condition 4.
For compact `K`, conditions 1 and 2 imply that `V` is the sum of the spans of the orbits. Each
of these is a finite-dimensional continuous representation, hence completely reducible. So `V`
is an algebraic direct sum of finite-dimensional irreducible `K`-invariant subspaces, each
continuous. Conversely, (a) with the errata implies 1 and 2. Countability of the decomposition
is not imposed. For geometric data, (b) and condition 3 both say that the differential of the
`K`-action is `π` on `𝔨`, the complexification of the whole Lie algebra of `K` (G1), whose
real elements `X` give the curves `exp(tX)` of (b).

Irreducibility and admissibility are the Library's `IsIrreducibleGKModule` and
`IsAdmissibleGKModule`, which apply to any `K` and `L`.

### `HarishChandraPair.IsUnitarizable P ρ π`

There is a positive definite Hermitian form on `V` (`Langlands.InvariantPositiveForm ρ`, so
invariant under every `ρ(k)`) with `⟨π(X) v, w⟩ + ⟨v, π(X) w⟩ = 0` for every `X ∈ 𝔤₀`. When
`𝔤₀` is a real form of `𝔤` (condition 1 of `IsCompatible`), this is the infinitesimal
unitarity of Knapp–Vogan (0.5). For `SU(p, q)` with `𝔤₀ = 𝔰𝔲(p, q)` it is the Library's
`IsSpecialUnitaryUnitarizable`. For the empty set `𝔤₀` the skewness condition is vacuous.

### The complex and its cohomology

- `equivariantCochains P ρ q`: the alternating `q`-linear maps `f : 𝔤^q → V` with
  `f(Ad(k) x₀, …, Ad(k) x_{q-1}) = ρ(k) f(x₀, …, x_{q-1})` for every `k ∈ K`.
- `cochains P ρ π q`: the intersection of `relativeCochains π P.kAlgebra q` with the
  `K`-equivariant maps. A relative cochain vanishes when one argument lies in `𝔨` and is
  `𝔨`-equivariant: `π(y) f(x) = ∑_i f(x₀, …, [y, x_i], …, x_{q-1})` for `y ∈ 𝔨`. The
  alternating maps on `𝔤` that vanish when one argument lies in `𝔨` are the alternating maps
  on `𝔤/𝔨`, so the cochains are the elements of `Hom_K(Λ^q(𝔤/𝔨), V)` that are
  `𝔨`-equivariant.
- `differential_apply_ad`: if `ρ(k) π(X) = π(Ad(k) X) ρ(k)` (condition 4 of `IsGKModule`) and
  `f` is `K`-equivariant, then
  `(d f)(Ad(k) x₀, …, Ad(k) x_q) = ρ(k) (d f)(x₀, …, x_q)` for the Chevalley–Eilenberg
  differential `d`. The proof applies `ρ(k)` to each term of the formula for `d f`: the terms
  `π(x_j) f(…)` by the hypothesis and the `K`-equivariance of `f`, the terms
  `f(…, [x_i, x_j], …)` by `Ad(k) [x_i, x_j] = [Ad(k) x_i, Ad(k) x_j]` (`ad_lie`). Without
  the hypothesis the differential of a `K`-equivariant map need not be `K`-equivariant.
- `cocycles P ρ π q`: the cochains `f` with `chevalleyEilenbergDifferential π q f = 0`.
- `coboundaries P ρ π q`: a submodule of the cocycles. It is `0` in degree `0`. In degree
  `q + 1` it consists of the cocycles equal to `chevalleyEilenbergDifferential π q h` for a
  cochain `h` of degree `q`. This is the same construction as the Library's
  `relativeCoboundaries`, with the `K`-equivariant cochains.
- `cohomology P ρ π q`: the quotient of the cocycles by the coboundaries.
- `tensorCohomology P ρ π σK σ q`: `cohomology` for the representations on `V ⊗ W` in which
  `K` acts by Mathlib's `Representation.tprod`, `k ↦ ρ(k) ⊗ σK(k)`, and `𝔤` by the Library's
  `lieTensorRepresentation`, `X ↦ π(X) ⊗ 1 + 1 ⊗ σ(X)`. The definition takes any
  representations `ρ, π, σK, σ`.

**Classical meaning.** Let the pair data be compatible, `𝔤` finite-dimensional, and `(ρ, π)`
satisfy `IsGKModule`. Then:

- An alternating map `f` that vanishes when one argument lies in `𝔨` and is `K`-equivariant is
  `𝔨`-equivariant, so `cochains P ρ π q` is `Hom_K(Λ^q(𝔤/𝔨), V)`, the quotient model. Indeed,
  let `γ` have tangent vector `X` and let `ℓ` be a linear functional on `V`. By
  `K`-equivariance,
  `ℓ(f(Ad(γ(t)) x₀, …, Ad(γ(t)) x_{q-1})) = ℓ(ρ(γ(t)) f(x))`. The right side has derivative
  `ℓ(π(X) f(x))` at `0` by condition 3 of `IsGKModule`. In a basis of `𝔤`, the left side is a
  polynomial in the coordinates of the vectors `Ad(γ(t)) x_i`, which are differentiable at
  `0` with derivatives the coordinates of `[X, x_i]` (`hasDerivAt_ad`) and equal the
  coordinates of `x_i` at `t = 0` (`tangent_zero`); by the product rule its derivative is
  `∑_i ℓ(f(x₀, …, [X, x_i], …, x_{q-1}))`. Linear functionals separate the points of `V`, so
  `π(X) f(x) = ∑_i f(x₀, …, [X, x_i], …, x_{q-1})` for every tangent vector `X`, hence for
  every `X ∈ 𝔨`, both sides being linear in `X` (`kAlgebra_le_span_tangent`). The module does
  not prove this in Lean; the definition of `cochains` keeps the `𝔨`-equivariance so that
  the cochains are a subspace of the Library's `relativeCochains` of `(𝔤, 𝔨)` for all pair
  data. The argument uses only compatibility, not geometric data.
- The differential maps cochains to cochains: it preserves the relative cochains of
  `(𝔤, 𝔨)` (Vogan–Zuckerman, Definition 3.1) and `K`-equivariance (`differential_apply_ad`).
  So `cohomology P ρ π q` is the cohomology of the complex `Hom_K(Λ^•(𝔤/𝔨), V)`.
- Knapp–Vogan (2.127a), printed pp. 164–165, use instead the complex `Hom_K(Λ^q 𝔭, V)` for an
  `Ad(K)`-stable complement `𝔭` of `𝔨` in `𝔤`. Whenever such a complement exists,
  `𝔭 → 𝔤/𝔨` is an isomorphism of `K`-modules, and restriction of alternating maps from `𝔤` to
  `𝔭` identifies the quotient model `Hom_K(Λ^q(𝔤/𝔨), V)` with `Hom_K(Λ^q 𝔭, V)`. For
  `K` compact, `𝔤` finite-dimensional and `Ad` continuous, a complement exists: averaging a
  projection of `𝔤` onto `𝔨` over the Haar probability measure of `K` gives an
  `Ad(K)`-equivariant projection, whose kernel is a stable complement. Knapp–Vogan's
  `Ad` is differentiable (printed p. 67), and geometric data have continuous `Ad` (G3). The
  fields of the structure constrain `Ad` only algebraically, and then compactness is not
  enough. Take `K = ℝ/ℤ`, abelian `𝔤 = ℂe₁ ⊕ ℂe₂` with `𝔨 = ℂe₁` and `𝔤₀ = ℝe₁ ⊕ ℝe₂`, a
  nonzero `ℚ`-linear map `f : ℝ → ℝ` vanishing on `ℚ`, and `Ad([s])` fixing `e₁` and sending
  `e₂` to `e₂ + f(s) e₁`. Relate to `e₁` a curve `t ↦ [r(t)]` with `r(0) = 0`, `r(t)` rational
  and `|r(t) − t| < t²` for `t ≠ 0`, which is differentiable at `0` with tangent vector `e₁`
  in the circle coordinate. `Ad` is trivial along this curve, so conditions 1–6 hold. Every
  complementary line `ℂ(e₂ + c e₁)` is moved by each `[s]` with `f(s) ≠ 0`. Without
  compactness a stable complement need not exist even for continuous `Ad`: for the real affine
  group `{x ↦ a x + b}` with `K` the translations, `𝔤 = ℂH ⊕ ℂX` with `[H, X] = X`,
  `𝔨 = ℂX` and `Ad(t) H = H − t X`; every complementary line `ℂ(H + c X)` is moved by the
  translations `t ≠ 0`. The quotient model needs no complement.
- For geometric data with `K` compact and `(ρ, π)` a `(𝔤, K)`-module in the sense of
  Knapp–Vogan (1.86) (equivalently, by the discussion of `IsGKModule`, satisfying
  `IsGKModule`), `cohomology P ρ π q` is therefore the relative cohomology `H^q(𝔤, K; V)` of
  Knapp–Vogan (2.127a). The argument of the first item uses only `tangent_zero`,
  `hasDerivAt_ad` and `kAlgebra_le_span_tangent`, which geometric data satisfy by (G3) and
  (G4) (with the chain rule for `hasDerivAt_ad`), and the stable complement exists by the
  averaging argument.
- If `(σK, σ)` also satisfies `IsGKModule`, then so does the tensor product: a vector of
  `V ⊗ W` lies in `U ⊗ U'` for finite-dimensional `K`-stable subspaces `U ⊆ V` and `U' ⊆ W`,
  on which every linear functional is a sum of products of functionals of `U` and `U'`, so
  that continuity and the derivative condition follow from those of the factors and the
  product rule; the covariance condition 4 holds on each summand of `π(X) ⊗ 1 + 1 ⊗ σ(X)`.
  So `tensorCohomology P ρ π σK σ q` is the cohomology of `Hom_K(Λ^•(𝔤/𝔨), V ⊗ W)`, and for
  geometric data with `K` compact it is `H^q(𝔤, K; V ⊗ W)` of Knapp–Vogan. In Matsushima's
  formula `V` is the `(𝔤, K_∞)`-module of a representation `π_∞` and `W` the complexified
  coefficient system, a finite-dimensional representation of the real group restricted to
  `K_∞`, with `σ` its complexified differential.

Without these hypotheses the definitions keep their literal meaning. For example, for
`K = (ℝ, +)`, `𝔤 = 𝔨 = ℂ` abelian, the empty tangent relation, `Ad` and `ρ` trivial on `V = ℂ`
and `π(z) v = z v`, the conditions of `IsGKModule` hold, and the `K`-invariant element `1` of
`Hom_K(Λ^0(𝔤/𝔨), V) = V` is not a cochain, since it is not `𝔨`-equivariant. These pair data
are not compatible. On the compatible but not geometric data on `U(1)` described under
`IsCompatible`, the module `V = ℂ` with `ρ(k) v = k v` and `π = 0` satisfies `IsGKModule`, and
its cohomology in degree `0` is the space `V^K = 0` of `K`-invariant vectors; for the genuine
differential, `V` is not a `(𝔤, K)`-module with `π = 0`.

## Notes

- If `K` is the trivial group, `cochains` is the Library's `relativeCochains`
  of `(𝔤, 𝔨)` and `cohomology` is `relativeLieAlgebraCohomology`.
- The module imports Mathlib's derivatives and representation theory, the Library's
  `FiniteVectors`, `Langlands.Representation.Unitary.Basic` (`InvariantPositiveForm`) and
  `RelativeLieCohomology`.
