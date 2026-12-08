# Existence of the Harish-Chandra module of a Fréchet representation

The module `Langlands.Representation.RealReductive.HarishChandraModuleExists` states,
and does not prove, that every Fréchet representation of a linear real reductive group
has a Harish-Chandra module: the smooth `K`-finite vectors carry the restricted action
of `K` and the derived action of `𝔤_ℂ`, and these form a `(𝔤_ℂ, K)`-module.

## The statement

`Langlands.RealReductive.HarishChandraModuleExistsStatement.{u, v, w} : Prop` says: for
every ring `𝔸 : Type u` that is a finite-dimensional real algebra carrying its module
topology (`[Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
[IsModuleTopology ℝ 𝔸]`), every topological group `G : Type v`, every structure
`R : Langlands.RealReductive.RealReductiveGroup 𝔸 G` and every
`π : Langlands.RealReductive.FrechetRepresentation.{v, w} G`,

```
∃ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π))
  (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)),
  IsHarishChandraModuleOf R π ρ dπ
```

holds. The binders are those of the module
`Langlands.Representation.RealReductive.HarishChandraModule`, with the same universes.
There is no hypothesis on `π`: no admissibility, irreducibility or unitarity. There is
none on `R` either: no inner type and no connectedness.

Write `K = R.maximalCompact`, `𝔤 = R.lieAlgebra`, `𝔤_ℂ = R.complexLieAlgebra =
ℂ ⊗_ℝ 𝔤`, `V = π.Space`, `V^∞ = smoothVectorsFrechet R π`, `V_K` for the `K`-finite
vectors and `dπ(X) = lieDerivativeFrechet R π X` for `X ∈ 𝔤`. Then
`harishChandraSpace R π` is `V_K ∩ V^∞`, and in words the proposition says:

- `V_K ∩ V^∞` is stable under `π(k)` for `k ∈ K` and under `dπ(X)` for `X ∈ 𝔤`;
- the complex-linear extension of `X ↦ dπ(X)|_{V_K ∩ V^∞}` to `𝔤_ℂ` is a Lie algebra
  homomorphism into `End_ℂ(V_K ∩ V^∞)`;
- with the restricted action of `K`, this is a `(𝔤_ℂ, K)`-module for the pair
  `R.harishChandraPair`.

These are the three clauses of `IsHarishChandraModuleOf R π ρ dπ`, all defined in
`Langlands.Representation.RealReductive.HarishChandraModule`:

- `(ρ k x : V) = π.action k x` for `k : K` and `x ∈ V_K ∩ V^∞`. So `π(k)` maps
  `V_K ∩ V^∞` into itself and `ρ` is the restriction.
- `(dπ (1 ⊗ₜ X) x : V) = lieDerivativeFrechet R π X x` for `X : 𝔤`. So `dπ(X)` maps
  `V_K ∩ V^∞` into itself and `dπ(1 ⊗ X)` is its restriction. Since `dπ` is
  complex-linear and `c ⊗ X = c • (1 ⊗ X)`, `dπ` is the complex-linear extension of
  `X ↦ dπ(X)`. Since `dπ` is a Lie algebra homomorphism and
  `⁅1 ⊗ X, 1 ⊗ Y⁆ = 1 ⊗ ⁅X, Y⁆`, the restricted derivatives depend real-linearly on `X`
  and satisfy `dπ(⁅X, Y⁆) = ⁅dπ(X), dπ(Y)⁆`.
- `R.IsGKModule ρ dπ`, the alias of `R.harishChandraPair.IsGKModule ρ dπ` (module
  `Langlands.Representation.Archimedean.HarishChandraPair`). It has four conditions.
  Every vector is `K`-finite for `ρ`. For every vector `v` and every complex-linear
  functional `ℓ`, continuous or not, `k ↦ ℓ(ρ(k) v)` is continuous on `K`. If
  `R.IsPairTangent γ x`, then `t ↦ ℓ(ρ(γ t) v)` has derivative `ℓ(dπ(x) v)` at `0`;
  here `γ` is a curve in `K` with `γ 0 = 1`, and `x = 1 ⊗ Y` with `Y ∈ 𝔤` the derivative
  at `0` of `t ↦ γ t` in `𝔸`. Finally, `ρ(k) dπ(x) = dπ(Ad(k) x) ρ(k)` with
  `Ad = R.pairAdjoint`.

**Hilbert representations.** `HilbertRepresentation.toFrechet` (module
`Langlands.Representation.RealReductive.SmoothVectors`) regards a Hilbert representation
as a Fréchet representation with the same carrier and the same action. Applied to
`π.toFrechet`, the statement gives the Harish-Chandra module of a Hilbert
representation `π`.

**Uniqueness.** When `(ρ, dπ)` exists it is unique, so later statements may speak of
"the" Harish-Chandra module of `π`. This module does not prove uniqueness; the
argument is short. Suppose `(ρ, dπ)` and `(ρ', dπ')` both satisfy
`IsHarishChandraModuleOf R π`. The first clause gives `ρ(k) x = ρ'(k) x` after the
injective inclusion into `V`, so `ρ = ρ'`. The second clause gives
`dπ(1 ⊗ X) = dπ'(1 ⊗ X)` for every `X ∈ 𝔤`. The elements `1 ⊗ X` span `𝔤_ℂ` over `ℂ`,
so the complex-linear maps `dπ` and `dπ'` are equal.

## Sources and comparison

- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed., AMS, 2000,
  `borel-wallach-2000-continuous-cohomology-2nd-ed` (SHA-256
  `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`; PDF page =
  printed page + 19).
  - 0.2.1, printed p. 2: the representations are continuous actions on locally
    convex, locally complete Hausdorff spaces.
  - 0.2.3, printed p. 3: `V^∞` is stable under `G`, and `π` defines a representation
    of `𝔤` on it.
  - 0.2.4, printed p. 3: for a fixed maximal compact subgroup `K`, `V_K ∩ V^∞` is
    stable under `𝔤`.
  - 0.2.5, printed p. 3: the definition of a `(𝔤, K)`-module.
  - 0.2.6, printed p. 4: for every representation `V`, `V_K ∩ V^∞` is a
    `(𝔤, K)`-module.

  The present statement is the case of a linear real reductive group with
  `K = R.maximalCompact` and a Fréchet carrier. Of 0.2.6 it keeps only the first
  sentence, with the module structure given by restriction and differentiation.
  Borel–Wallach give no argument for the stability or for the module axioms.
- A. W. Knapp, *Representation Theory of Semisimple Groups*, Princeton, 1986,
  `knapp-1986-representation-theory-semisimple-groups` (SHA-256
  `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`; scanned, PDF
  page = printed page + 14), for representations on Hilbert spaces.
  - §III.3, printed pp. 51–52: `C^∞` vectors, and the derivative `φ(X)v` as the
    differential of `X ↦ Φ(exp X)v` at `0` (3.8a). By the chain rule this is the
    limit of the difference quotients (3.8b).
  - Proposition 3.9, printed pp. 53–54: `φ(X)` preserves the `C^∞` vectors, and `φ`
    is a representation of `𝔤`.
  - Proposition 3.11, printed p. 54: the `C^∞` vectors are stable under `Φ(g)`, and
    `Φ(g) φ(D) Φ(g)⁻¹ = φ(Ad(g) D)`.
  - Proposition 8.5, printed p. 208: for admissible `π`, the second paragraph of the
    proof shows that the `K`-finite vectors are stable under `π(𝔤)`.

The pair predicate `IsGKModule` is the Library's formulation of the `(𝔤, K)`-module
conditions; its relation to Knapp–Vogan (1.86) is described in
[HarishChandraPair](../Archimedean/HarishChandraPair.md), and see also
[HarishChandraModule](HarishChandraModule.md). It asks for local `K`-finiteness but not
for the semisimplicity of the `K`-module in Borel–Wallach 0.2.5. The Lie algebra acting
here is `𝔤_ℂ = ℂ ⊗_ℝ 𝔤`; Borel–Wallach let `𝔤` and its complex enveloping algebra
`U(𝔤)` act, which amounts to the same, since a complex Lie algebra homomorphism on
`𝔤_ℂ` is the complex-linear extension of its restriction to `1 ⊗ 𝔤`.

## Why it holds

This module contains no proof. The argument below follows Borel–Wallach 0.2.3–0.2.6
and Knapp §III.3 and Proposition 8.5. In the Library's formulation, `v ∈ V^∞` means
that the iterated derivatives `dπ(X₁)(⋯ dπ(Xₖ)v)` exist for every word in `𝔤` and
have continuous orbit maps (`mem_smoothVectorsFrechet_iff`).

- *`V^∞` is stable.* Let `v ∈ V^∞` and `g ∈ G`. Then
  `π(exp tX) π(g) v = π(g) π(exp(t Ad(g⁻¹)X)) v`. So the difference quotients of
  `π(g) v` along `X` are `π(g)` applied to those of `v` along `Ad(g⁻¹)X`, and
  inductively the iterated derivatives of `π(g) v` are `π(g)` applied to iterated
  derivatives of `v`. Their orbit maps `h ↦ π(hg)w` are continuous. So `π(g) v ∈ V^∞`,
  and `π(g) dπ(X) π(g)⁻¹ = dπ(Ad(g) X)` on `V^∞` (Knapp, Proposition 3.11, for
  Hilbert spaces). Also `dπ(X) v ∈ V^∞`, because its iterated derivatives are
  iterated derivatives of `v`.
- *`V_K ∩ V^∞` is stable.* `π(k)` preserves `V_K` and `V^∞`. Let `v` lie in a
  finite-dimensional `K`-stable subspace `F ⊆ V^∞`; one can take the span of `π(K)v`.
  Then `π(k) dπ(X) w = dπ(Ad(k) X) π(k) w` for `w ∈ F`. So the span of the
  `dπ(X) w`, `X ∈ 𝔤`, `w ∈ F`, is `K`-stable. It is finite-dimensional, since
  `(X, w) ↦ dπ(X) w` is bilinear on `𝔤 × F`, which uses the real-linearity of the
  next item. Hence `dπ(X) v ∈ V_K`. Knapp argues differently in the proof of
  Proposition 8.5 (second paragraph). He shows that the span of `π(𝔤)π(U(𝔨_ℂ))v` is
  stable under `𝔨` and exponentiates. That argument uses that `K` is connected; the
  identity with `Ad(k)` does not.
- *Lie homomorphism.* The analytic input is that the orbit map `g ↦ π(g) v` of
  `v ∈ V^∞` is `C^∞` on `G`. Borel–Wallach 0.2.3 and Knapp §III.3 take this as the
  definition of a smooth vector. For the Library's formulation it has to be derived
  from the existence and continuity of the iterated derivatives. Then `dπ(X) v` is the
  value at `X` of the differential of `Y ↦ π(exp Y) v` at `0`. By the chain rule this
  differential is the limit of the difference quotients, so `dπ(X) v` is real-linear
  in `X` (Knapp, (3.8a–b)). The bracket relation `dπ(⁅X, Y⁆) = ⁅dπ(X), dπ(Y)⁆` on
  `V^∞` comes from the mixed second derivative at `0` of the `C²` function
  `(s, t) ↦ π(exp tX) π(exp sY) π(exp(-tX)) v = π(exp(s Ad(exp tX) Y)) v`.
  Differentiating first in `s` gives `dπ(Ad(exp tX) Y) v`, and then in `t` gives
  `dπ(⁅X, Y⁆) v`. Differentiating first in `t` gives
  `dπ(X) π(exp sY) v - π(exp sY) dπ(X) v`, and then in `s` gives
  `dπ(X) dπ(Y) v - dπ(Y) dπ(X) v`; this step uses the symmetry of the mixed partials
  of `(r, s) ↦ π(exp rX exp sY) v`. Knapp's proof of Proposition 3.9 (Hilbert spaces)
  compares second-order difference quotients instead: one along a `C¹` curve with
  tangent vector `⁅X, Y⁆` (3.12), and one along `(s, t) ↦ π(exp sX exp tY) v` (3.13).
  A real Lie algebra homomorphism `𝔤 → End_ℂ(V_K ∩ V^∞)` extends complex-linearly to
  a complex Lie algebra homomorphism on `ℂ ⊗_ℝ 𝔤`, since
  `⁅a ⊗ X, b ⊗ Y⁆ = ab ⊗ ⁅X, Y⁆`.
- *`(𝔤_ℂ, K)`-module.* Fix `v ∈ V_K ∩ V^∞` and a finite-dimensional `K`-stable
  `F ⊆ V_K ∩ V^∞` containing it.
  - *`K`-finiteness:* `v ∈ V_K`, and `F` lies in `V_K ∩ V^∞`.
  - *Continuity:* `k ↦ π(k) v` is continuous into `F` with its subspace topology, the
    unique Hausdorff vector topology of a finite-dimensional space. Every linear
    functional is continuous on `F`.
  - *Derivatives:* let `R.IsPairTangent γ x`. By definition `γ 0 = 1`, `x = 1 ⊗ Y`,
    and the curve `t ↦ γ t` in `𝔸` has derivative `Y ∈ 𝔤` at `0`. The image of `G`
    in `𝔸ˣ` is a closed subgroup with Lie algebra `𝔤`, and the orbit map of `v` is
    `C¹`. So by the chain rule `π(γ t) v` has derivative `dπ(Y) v` at `0`. Its
    difference quotients lie in `F`, which is closed, so `dπ(Y) v ∈ F`. A linear
    functional on `F` is continuous, so `t ↦ ℓ(π(γ t) v)` has derivative
    `ℓ(dπ(Y) v) = ℓ(dπ(x) v)`.
  - *Covariance:* `ρ(k) dπ(x) = dπ(Ad(k) x) ρ(k)` holds for `x = 1 ⊗ X` by the identity
    with `Ad(k)` above. It holds for all `x ∈ 𝔤_ℂ` by complex-linearity, since
    `R.pairAdjoint k` is `1 ⊗ Ad(k)`.

The tangent curves of `R.harishChandraPair` and their tangent vectors in `1 ⊗ 𝔤` are
those of `R.IsPairTangent`. The theorem `Langlands.RealReductive.harishChandraPairCompatible`
(module `Langlands.Representation.RealReductive.PairCompatibleProof`) proves
`HarishChandraPairCompatibleStatement`: the pair is compatible, and in particular these
tangent vectors span `R.kAlgebra` over `ℂ`. So the derivative condition constrains
`dπ` on all of `R.kAlgebra`. The argument above uses neither compactness nor maximality
of `R.maximalCompact`.
