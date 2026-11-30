# Statement: continuity of coefficient actions on analytic scalar extensions

This module states, without proof, that a topological group acting on the
extension field `L` of a scalar extension through isometric automorphisms
over `K`, with continuous orbits, acts on the scalar extension of a Hausdorff
`K`-analytic space in a way that passes the continuity tests
`IsContinuousSemilinearAction` (module `SemilinearAnalyticContinuity`).

## The statement

`CoefficientActionContinuityStatement : Prop` (namespace
`Langlands.Analytic.SpaceOverField`). Let

- `e : K ⟶ L` be an arrow of `CompleteUltrametricField`, that is, an isometric
  embedding of complete ultrametric fields;
- `X` be an object of `K.CompatibleAnalyticCategory`, an analytic space over
  `K`, whose underlying topological space `K.underlyingSpace.obj X` is
  Hausdorff;
- `G` be a topological group;
- `φ : G →* CoefficientAutomorphisms e` be a group homomorphism into the
  isometric automorphisms of `L` that fix the image of `K` (module
  `GroundFieldExtensionSemilinearAction`), such that for every `a : L` the
  orbit map `g ↦ coefficientFieldMap (φ g) a` is continuous. In other words,
  `φ` is continuous for the topology of pointwise convergence on `L`.

Then the composite
`(coefficientAnalyticAction e X).comp φ : G →* Aut (scalarExtendedSpace e X)`
satisfies `IsContinuousSemilinearAction`. Here `coefficientAnalyticAction e X`
lets an automorphism `σ` act on the scalar extension `scalarExtendedSpace e X`
by its coefficient lift, the Cartesian lift of the field automorphism `σ⁻¹`
along the projection to `X`.

The fields `K` and `L` lie in universe `u`, the analytic category of `X` has
universe parameters `u` and `v`, and `G` lies in universe `z`.

Unfolded, the conclusion says: for every affinoid probe `U` of the scalar
extension (`SemilinearAffinoidProbe`: an affinoid domain presented with a
greatest chart), every function `s` in the bounded algebra of that chart, and
every `ε > 0`, the set of `g` for which `U.IsNearIdentity (ρ g) s ε` holds is
a neighbourhood of `1`. That is, for `g` near `1` the automorphism `ρ g`
restricts to an automorphism of `U`, and the pullback of `s` differs from `s`
by at most `ε` at every point of the spectrum of a common representative.

## Original sources and derived provenance

V. G. Berkovich, *Vanishing cycles for formal schemes*, Invent. Math. 115
(1994), 539–571, registered as
`berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`, §6,
printed pp. 557–560 (PDF pp. 19–22):

- At the start of §6 (p. 557) all analytic spaces are assumed to be Hausdorff.
  An element of the set `E(X)` consists of finitely many compact analytic
  domains `U_i`, finitely many analytic functions `f_ij` on each and positive
  numbers `t_ij`. Two morphisms `φ, ψ : Y → X` satisfy `d(φ, ψ) < ε` when
  `φ⁻¹(U_i) = ψ⁻¹(U_i)` and the spectral norm of `φ_i* f_ij − ψ_i* f_ij` is at
  most `t_ij`. This defines a uniform structure on `Mor(Y, X)`, and the
  automorphism group `G(X)` carries the induced topology. For an extension of
  non-Archimedean fields `K/k` this gives the topological group `G_k(K)`, which
  for the completion of an algebraic closure is canonically isomorphic to
  `Gal(k^s/k)`.
- p. 558: every element of `E(X)` is dominated by an infimum of elements given
  by single triples `(U, f, t)` with `U` an affinoid domain. Proposition 6.1:
  for a finite family `𝒰` of affinoid domains, every `ε` with `|s(ε)| ⊂ |𝒰|`
  is dominated by some `δ` with `s(δ) = 𝒰`.
- p. 559, Lemma 6.6(iv): if `X` and `Y` are over `k` and `Z` is `k`-analytic
  (or the other way round), the canonical map
  `Mor_k(Y, X) → Mor_k(Y ×_k Z, X ×_k Z)` is a uniform homeomorphism onto its
  image.
- p. 559, Proposition 6.4: for a `k`-analytic group `G` acting on a
  `k`-analytic space `X`, with scalar extension `X̄` to the completion of an
  algebraic closure of `k`, the canonical homomorphisms `G(k) → G_k(X)` and
  `G(k) × Gal(k^s/k) → G_k(X̄)` are continuous. The proof on p. 560 obtains the
  continuity of `Gal(k^s/k) → Mor_k(X̄, X̄)` from Lemma 6.6(iv).

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
(unfinished manuscript, 1995–1996), registered as
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`
(folder SHA-256
`e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`, PDF
member SHA-256
`91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`), §1.1,
printed p. 2: an action of a topological group on an analytic space is
continuous if the induced homomorphism to `G(X)` is continuous, and
Example 1.1.1(i): "If X is k-analytic, then the evident action of the Galois
group Gal_k = Gal(k^s/k)" on the scalar extension of `X` to the completion of
an algebraic closure "is continuous", citing Proposition 6.4 above.

The sources state the case where `L` is the completion of an algebraic closure
of `K` and `G` is the absolute Galois group. The Lean statement allows any
extension `L` and any topological group acting through isometric automorphisms
over `K` with continuous orbits. This generalization is derived by the same
argument. The space `M(L)` is a single point, its only compact analytic domain
is `M(L)` itself and its analytic functions are the elements of `L`, so the
topology of `G_K(M(L))` is the topology of pointwise convergence on `L`. The
orbit hypothesis therefore makes `G → G_K(M(L))` continuous, and Lemma 6.6(iv)
with `X = Y = M(L)` and `Z` the given `K`-analytic space makes the induced
action on the scalar extension continuous.

The Lean conclusion uses the Library's continuity tests: single triples given
by an affinoid probe with a greatest chart, a function on it and a bound, each
required to hold near the identity. By the remark on p. 558 such triples
suffice to describe Berkovich's topology, and the page of
`SemilinearAnalyticContinuity` describes the relation of these tests to §1.1.
The comparison of the probes with arbitrary compact analytic domains is not
formalized here.

A direct proof is expected to run as follows; none of it is formalized here.

1. The probe is compact, so it lies in finitely many scalar-extended affinoid
   charts `W ⊗̂ L` of the atlas of `X`. Every coefficient automorphism
   commutes with the projection to `X` and so preserves each of them. By
   Proposition 6.1 it suffices to test functions on these extended charts.
2. A function on `W ⊗̂ L` is approximated by a finite sum `Σ h_i ⊗ a_i` with
   `h_i` functions on `W` and `a_i ∈ L`. The pullback by the automorphism
   attached to `σ` changes this sum by `Σ h_i ⊗ (τ(a_i) − a_i)`, where `τ` is
   `σ` or `σ⁻¹` according to the direction of the field map. Since `σ` is an
   isometry, `|σ⁻¹(a_i) − a_i| = |a_i − σ(a_i)|`, so the spectral norm of the
   change is at most `max_i ‖h_i‖ · |σ(a_i) − a_i|`.
3. Continuity of the finitely many orbits of the `a_i` makes this small for
   `g` near `1`.

The module `GroundFieldExtensionCompactTests` proves estimates of this kind
at the level of atlases: for an affinoid atlas over `K` and a group acting on
`L` with norm-continuous orbits, compact analytic domains of the saturated
scalar-extended atlas are invariant under an open subgroup, and chartwise
spectral displacement bounds hold near the identity. Their relation to
`SemilinearAffinoidProbe.IsNearIdentity` for `coefficientAnalyticAction` is
not established here.

## Scope

This is a `lean.statement`: nothing is proved here. Its proof is a separate
obligation.
