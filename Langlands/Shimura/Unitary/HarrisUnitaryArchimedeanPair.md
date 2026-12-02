# The pair `(𝔤, K₀,∞)` of the unitary group of a Harris datum

Module `Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair`, namespace `Langlands.Shimura`.

This module gives the pair data `Langlands.Archimedean.HarishChandraPair` (module
`Representation/Archimedean/HarishChandraPair`) of the real unitary group of Harris's
signature: signature `(n - 1, 1)` at one real place and `(n, 0)` at the others. The group is the
Library's matrix model, the unitary group of `harrisArchimedeanInvolution n I d`. For a central
simple CM datum `D` with Harris signature charts `C`, `D.unitaryArchimedeanChartEquiv C`
(module `UnitaryLocalPoints`) identifies the archimedean points `G₀(ℝ)` of the unitary group
`G₀ = D.rationalUnitaryGroupScheme` with this model. The module also defines what it means for a
`(𝔤, K₀,∞)`-module to occur at the archimedean place in a subrepresentation `T₀` of the `L²` of
`G₀(ℚ)\G₀(𝔸)`. With these notions one can state the archimedean part of Clozel's Proposition
4.11: an automorphic representation of `G₀` has nonzero `(𝔤, K₀,∞)`-cohomology with
coefficients in Clozel's coefficient system.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991), source `clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`; PDF page = printed page − 95.
  Printed p. 118, before Lemma 3.9: the cohomology `H^i(𝔲, K, ρ ⊗ ξ^ν)` of a representation
  `ρ` of the real unitary group `U(ℝ) ≅ U(p, q)`, "en posant `𝔲 = Lie U(ℝ) ⊗ ℂ`, et `K ⊂ U(ℝ)`
  étant un sous-groupe compact maximal". Printed p. 129, Proposition 4.11(ii):
  `ep(𝔤_v, K_v; τ_v ⊗ ξ_v) ≠ 0` for every archimedean place `v`, the Euler–Poincaré
  characteristic of the `(𝔤_v, K_v)`-cohomology.
- The `(𝔤, K)`-formalism is that of `HarishChandraPair`, which follows A. W. Knapp and
  D. A. Vogan, Jr., *Cohomological Induction and Unitary Representations*, Princeton University
  Press (1995), source `knapp-vogan-1995-cohomological-induction`, SHA-256
  `c41bc01a21f09a611f033a502dcdc3eceb34f4c854c274dbf3bfc7a8bc84d824`; PDF page = printed page + 22.
  Printed p. 67, (1.64): a pair `(𝔤, K)` consists of a finite-dimensional complex Lie algebra
  `𝔤` and a compact Lie group `K` such that the complexified Lie algebra `𝔨` of `K` is a
  subalgebra of `𝔤`, `K` acts on `𝔤` by automorphisms `Ad(k)` extending the adjoint action on
  `𝔨`, and the differential of `Ad` is `ad(𝔨)`; "since `K` is compact, we can choose a subspace
  `𝔭 ⊂ 𝔤` stable under `Ad(K)` such that `𝔤 = 𝔨 ⊕ 𝔭`". (1.65): the case of a compact subgroup
  `K` of a real Lie group `G` with complexified Lie algebra `𝔤`. Printed p. 165, (2.127a): the
  complex `Hom_K(Λ^q 𝔭, V)` computing relative Lie algebra cohomology. See also
  `HarishChandraPair.md`.

## The model

Fix `n ≥ 1`, an index type `I` (in applications the real embeddings `E →+* ℝ` of the totally real
field) with decidable equality, and a distinguished index `d`. Let
`σ = harrisArchimedeanInvolution n I d` be the involution of `A = ∏_{i ∈ I} M_n(ℂ)` given by
`σ(X)_i = J_i X_i^* J_i`, where `J_d = signatureMatrix n (n - 1) = diag(1, …, 1, -1)` and
`J_i = 1` for `i ≠ d`. The group `σ.unitary` consists of the units `g` of `A` with `g σ(g) = 1`.
It is `U(n - 1, 1) × ∏_{i ≠ d} U(n)`. At `n = 0` the matrix definitions give the trivial group
and zero Lie algebras.

The complexified Lie algebra `HarrisUnitaryLieAlgebra n I = ∏_{i ∈ I} 𝔤𝔩_n(ℂ)` and its real form
`𝔤₀ = harrisUnitaryRealForm n I d = {X | X + σ(X) = 0} = ∏_i 𝔲(J_i)` are defined in the module
`UnitaryArchimedeanCoefficient`. There the map `X ⊗ z ↦ z X` identifies `𝔤₀ ⊗_ℝ ℂ` with `𝔤`.
The same module defines the tangent relation `IsHarrisUnitaryTangent γ X`: `γ(0) = 1`, and the
entries of `γ(t)` have the entries of `X` as derivatives at `0`.

## Definitions

- `HarrisUnitaryLieAlgebra.mkMonoidHom`: `X ↦ X` from `A` to the associative algebra of `𝔤`, as
  a monoid homomorphism. `matrices_sub` computes differences componentwise.
- `harrisUnitaryLieUnit : σ.unitary →* 𝔤ˣ`, `g ↦ g`.
- `harrisUnitaryAd`: the adjoint action `Ad(g) X = g X g⁻¹` of `σ.unitary` on `𝔤`.
  `harrisUnitaryAd_apply` and `matrices_harrisUnitaryAd` compute it, and `harrisUnitaryAd_lie`
  shows that each `Ad(g)` preserves the bracket.
- `harrisUnitaryK n I d : Subgroup σ.unitary`: the elements `g` with `g_d J_d = J_d g_d`.
  `harrisUnitaryK_commute` restates the condition. An element of `U(n - 1, 1)` commuting with
  `J_d` is block diagonal with blocks in `U(n - 1)` and `U(1)`. So
  `harrisUnitaryK n I d = U(n - 1) × U(1) × ∏_{i ≠ d} U(n)`, which is a maximal compact
  subgroup `K₀,∞` of `σ.unitary`.
- `harrisUnitaryKAlgebra n I d : LieSubalgebra ℂ 𝔤`: the subalgebra
  `𝔨 = {X | X_d J_d = J_d X_d} = 𝔤𝔩_{n-1}(ℂ) × 𝔤𝔩_1(ℂ) × ∏_{i ≠ d} 𝔤𝔩_n(ℂ)`
  (`mem_harrisUnitaryKAlgebra`). It is the complexified Lie algebra of `K₀,∞`.
  `harrisUnitaryAd_mem_kAlgebra`: `Ad(k)` preserves `𝔨` for `k ∈ K₀,∞`.
- `harrisUnitaryPair n I d : HarishChandraPair (harrisUnitaryK n I d) 𝔤` has `kAlgebra = 𝔨`,
  `realForm = 𝔤₀`, `ad = harrisUnitaryAd` restricted to `K₀,∞`, and `IsTangent` given by
  `IsHarrisUnitaryTangent` on curves in `K₀,∞` viewed in `σ.unitary`.
- `harrisUnitaryTensorCohomology ρ π ξK ξ q` is `HarishChandraPair.tensorCohomology` of
  `harrisUnitaryPair` for `(ρ, π)` on `V` and, on `W`, the restriction `ξK|_{K₀,∞}` of a
  representation `ξK` of `σ.unitary`, with a representation `ξ` of `𝔤`. When `(ρ, π)` is a
  `(𝔤, K₀,∞)`-module and `ξ` is the differential of a finite-dimensional `ξK`
  (`IsHarrisUnitaryDifferential ξK ξ`), this is `H^q(𝔤, K₀,∞; V ⊗ W)`. For Clozel's coefficient
  system (`HarrisSignatureCharts.IsClozelCoefficient`) it is Clozel's
  `H^q(𝔤, K; τ_∞ ⊗ ξ)` for the product of the archimedean places.

The topology of `harrisUnitaryK n I d` is the subspace topology from the units of `A` with their
usual topology (`Units` of the product of matrix spaces). `HarishChandraPair.IsGKModule` uses
this topology.

### The pair data are those of the Lie group `K₀,∞`

`HarishChandraPair` is the data of a pair for an abstract group. `HarishChandraPair.md` calls
such data *geometric* when `𝔤` is finite-dimensional, `K` is a Lie group with its Lie group
topology, `𝔨` is the complexification of the whole Lie algebra of `K`, `Ad` is continuous with
the properties of Knapp–Vogan (1.64), and the related curves are genuine with tangent vectors
spanning `𝔨`. For `I` finite, the data of `harrisUnitaryPair` are geometric:

- `𝔤 = ∏_{i ∈ I} 𝔤𝔩_n(ℂ)` is finite-dimensional, of dimension `|I| n²`.
- `K₀,∞` is a closed subgroup of the matrix group `A^×`, and it is compact. The subspace
  topology is its Lie group topology.
- A curve `γ` in `K₀,∞` with `IsHarrisUnitaryTangent γ X` is differentiable at `0` in `A`, with
  `γ(0) = 1` and derivative `X`. This is the genuine tangent relation of the matrix group.
- The tangent vectors are exactly the elements of `𝔨 ∩ 𝔤₀`. Differentiating `γ σ(γ) = 1` and
  `γ_d J_d = J_d γ_d` at `0` gives `X + σ(X) = 0` and `X_d J_d = J_d X_d`. Conversely
  `X ∈ 𝔨 ∩ 𝔤₀` is the tangent vector of `t ↦ exp(t X)`, which lies in `K₀,∞` because
  `σ(exp(tX)) = exp(t σ(X)) = exp(-tX)` and `exp(tX)_d` commutes with `J_d`.
- `𝔨 ∩ 𝔤₀` spans `𝔨` over `ℂ`. The space `𝔨` is stable under the conjugation `X ↦ -σ(X)` of `𝔤`
  with respect to `𝔤₀`, because `σ(X)_d = J_d X_d^* J_d` commutes with `J_d` when `X_d` does.
- `𝔤₀` is a real form of `𝔤` (`𝔲(p, q) ⊕ i 𝔲(p, q) = 𝔤𝔩_n(ℂ)`), and `Ad(g)` preserves it
  because `σ(g X g⁻¹) = σ(g)⁻¹ σ(X) σ(g) = g σ(X) g⁻¹` for `g σ(g) = 1`.
- For a tangent curve `γ` with vector `X` and `k ∈ K₀,∞`, the entries of `k γ(t) k⁻¹` have
  derivative `k X k⁻¹ = Ad(k) X`. The entries of `γ(t) Y γ(t)⁻¹`, with `γ(t)⁻¹ = σ(γ(t))`, have
  derivative `X Y - Y X` at `0`. For `I` finite, every linear functional on `𝔤` is a
  combination of the matrix entries.

Three further properties make these the data of a pair in the sense of Knapp–Vogan (1.64)–(1.65):

- **The whole Lie algebra of `K₀,∞`.** By the third and fourth items, `𝔨 ∩ 𝔤₀` is the Lie
  algebra of `K₀,∞` and `𝔨` is its complexification.
- **All genuine curves.** `IsTangent` relates every curve in `K₀,∞` through `1` whose entries are
  differentiable at `0` to its derivative. The family is closed under conjugation: if `γ` has
  tangent vector `X`, then `k γ k⁻¹` has tangent vector `Ad(k) X`.
- **The adjoint action and a stable complement.** `Ad` is the restriction to `K₀,∞` of
  conjugation in `A^×`, which is continuous (indeed smooth), extends the adjoint action of
  `K₀,∞` on `𝔨` and has differential `[X, -]`. The subspace `𝔭 = {X | X_d J_d = -J_d X_d, X_i = 0 for i ≠ d}`, the
  off-diagonal blocks at `d`, is an `Ad(K₀,∞)`-stable complement of `𝔨` in `𝔤`. Since
  `J_d² = 1`, every `X` is `(X + J X J) / 2 + (X - J X J) / 2` at `d`, with `J = J_d`; the first
  summand commutes with `J_d` and the second anticommutes with it. An element `k ∈ K₀,∞`
  commutes with `J_d`, so `k X k⁻¹` anticommutes with `J_d` when `X` does. With this complement,
  `HarishChandraPair.cohomology` is computed by Knapp–Vogan's complex `Hom_{K₀,∞}(Λ^q 𝔭, V)`
  (2.127a), as explained in `HarishChandraPair.md`.

The preceding matrix argument verifies the conditions of `HarishChandraPair.IsCompatible`
in finite products.

## Occurrence in the `L²` at the archimedean place

Let `D : CentralSimpleUnitaryData E K A m` be a central simple CM datum, with
`C : HarrisSignatureCharts D.toSecondKindInvolution m Φ`, and let
`G₀ = D.rationalUnitaryGroupScheme`. The Hilbert space in Lean is
`Lp ℂ 2 (canonicalMeasure ℚ G₀)`. The measure is on the canonical split-centre quotient
`[G₀]`. The centre of `G₀` is the restriction of scalars of the CM norm-one torus, so its
rational split part is trivial and `[G₀] = G₀(ℚ)\G₀(𝔸)`.

- `D.unitaryArchimedeanAdelic C` is the homomorphism
  `σ.unitary → G₀(𝔸) = AdelicGroupPoints ℚ G₀`, for
  `σ = harrisArchimedeanInvolution m (E →+* ℝ) C.distinguished`. It is the inverse of the chart `D.unitaryArchimedeanChartEquiv C` followed by
  the inclusion `AdelicGroupPoints.ofPlace ℚ G₀ (.inl Rat.infinitePlace)` of the archimedean
  points.
- `D.IsUnitaryArchimedeanEmbedding C hCST hG₀ T₀ ρ π emb` holds for the following data: a
  subrepresentation `T₀` of the right regular representation
  `R = canonicalL2RightAction ℚ G₀ hCST hG₀` of `G₀(𝔸)` on `L²(G₀(ℚ)\G₀(𝔸))`, a pair `(ρ, π)` of
  representations of `K₀,∞` and of `𝔤` on `V`, and a `ℂ`-linear map
  `emb : V → L²(G₀(ℚ)\G₀(𝔸))`. It requires four conditions.
  1. `emb` is injective.
  2. The image of `emb` lies in `T₀`.
  3. `emb(ρ(k) v) = R(k) emb(v)` for every `k ∈ K₀,∞`, acting through
     `unitaryArchimedeanAdelic`.
  4. For every curve `c` in `σ.unitary` through `1` with tangent vector `X`
     (`IsHarrisUnitaryTangent c X`) and every `v ∈ V`, the curve `t ↦ R(c(t)) emb(v)` in `L²`
     has derivative `emb(π(X) v)` at `t = 0`.

  The variables `hCST : CentralSplitTorusCharacterStatement` and
  `hG₀ : IsConnectedReductive G₀` are those that `canonicalL2RightAction` requires.

Condition 4 says that each vector `emb(v)` is differentiable along every one-parameter curve of
`G₀(ℝ)`, with derivative `emb(π(X) v)` again in the image. Every `X ∈ 𝔤₀` is a tangent vector,
of `t ↦ exp(tX)`, and `π` is `ℂ`-linear, so `π` on all of `𝔤` is determined by the action of
`G₀(ℝ)` on `emb(V)`. When `(ρ, π)` satisfies `HarishChandraPair.IsGKModule` for
`harrisUnitaryPair`, every vector of `V` is `K₀,∞`-finite. Conditions 1–4 then make `emb` an
injective map into the smooth `K₀,∞`-finite vectors of `T₀` in the classical interpretation.
Indeed, in coordinates `g(t) = exp(t₁X₁) ⋯ exp(t_sX_s)`, varying `t_j` by `h` multiplies
`g(t)` on the right by `exp(h Ad(g_{>j}(t)⁻¹) X_j)`, where `g_{>j}` is the product of the
later factors. Thus each coordinate derivative of the orbit map of `emb(v)` is a sum of
orbit maps of vectors `emb(π(X_k)v)` with smooth scalar coefficients. The orbit maps are
continuous in these coordinates by the one-parameter derivatives at zero and the isometry of
right translation. Iterating the coordinate formula gives smoothness.

The archimedean component of a closed irreducible subrepresentation `T₀` is the
`(𝔤, K₀,∞)`-module of the smooth `K₀,∞`-finite vectors of its archimedean factor. The
predicate is used in the form "there are an irreducible `(𝔤, K₀,∞)`-module `(ρ, π)` and an
`emb` with `IsUnitaryArchimedeanEmbedding`". It expresses that `T₀` contains a copy of an
irreducible `(𝔤, K₀,∞)`-module, mapped injectively and equivariantly into `T₀` at the
archimedean place, as in Clozel's statement that the archimedean components `τ_v` have
nonzero cohomology. The Lean predicate itself uses the tangent condition in item 4.

## Design

- The maximal compact subgroup is defined directly by the commutation condition at `d`. It
  does not depend on the Harris homomorphism `h`. For the unitary group, the centralizer of
  `h(ℂ^×)` is this compact group.
- The `L²` derivative in condition 4 is taken in the ambient space
  `Lp ℂ 2 (canonicalMeasure ℚ G₀)`, where `T₀` is a closed subspace when `T₀` is closed. The
  right action is that of the whole adelic group through `unitaryArchimedeanAdelic`.
- The coefficient system on `W` is a representation of the whole group `σ.unitary` with a
  representation of `𝔤`. `harrisUnitaryTensorCohomology` restricts it to `K₀,∞`, as
  `HarishChandraPair.tensorCohomology` requires.
