# Hecke characters on the fixed vectors of an irreducible unitary subrepresentation

Module `Langlands.Representation.Hecke.UnitaryCornerCharacter`, namespace `Langlands.Hecke`.

Let `G` be a Hausdorff topological group with a Haar measure `μ` and a compact open subgroup
`K`, and let `σ` be a representation of a group `A` on a complex Hilbert space `E` whose
operators preserve the inner product. Let `ι : G →* A` be a homomorphism such that every element
of `A` is a product `b * ι g` with `g ∈ G` and `b` commuting with every element of the image of
`ι`. If the corner algebra `HeckeAlgebra.Corner μ K hK` of `K`-bi-invariant test functions is
commutative, and an irreducible closed `σ`-invariant subspace `P` contains a nonzero vector
fixed by `σ (ι k)` for all `k ∈ K`, then the corner algebra acts on the `K`-fixed smooth vectors
of `σ ∘ ι` lying in `P` through a single character
(`exists_cornerCharacter_of_isIrreducibleSubrepresentation`).

The intended example is the right regular representation of an adelic group `A = G(𝔸)` on an
`L²` space, with `ι` the inclusion of the points at one place `p`: every adelic point is a
point with trivial component at `p`, which commutes with `G(F_p)`, times a point of `G(F_p)`
(`Langlands.Automorphic.DiscreteHeckeIsolation.generalLinearL2SphericalHeckeCharacter` in
`Langlands.Automorphic.GeneralLinearL2SphericalHeckeCharacterProof` applies it to `GL_{r+1}`).
The group `G` need not be unimodular.

| Declaration | Kind | Source |
| --- | --- | --- |
| `toSmoothFixed`, `coe_toSmoothFixed` | definition, theorem (proved) | internal |
| `smoothFixed_fixed` | theorem (proved) | internal |
| `inner_cornerAction_smoothPart` | theorem (proved) | internal |
| `corner_integrable` | theorem (proved) | internal |
| `norm_map_of_inner_map_map` | theorem (proved) | internal |
| `norm_cornerAction_smoothPart_le` | theorem (proved) | internal |
| `cornerAction_smoothPart_mem` | theorem (proved) | internal |
| `measureReal_doubleCosetSet_pos` | theorem (proved) | internal |
| `inner_cornerAction_doubleCoset` | theorem (proved) | internal |
| `fixedInToSmoothFixed`, `coe_fixedInToSmoothFixed` | definition, theorem (proved) | internal |
| `fixedCornerOperator`, `coe_fixedCornerOperator_apply` | definition, theorem (proved) | internal |
| `fixedInToSmoothFixed_fixedCornerOperator` | theorem (proved) | internal |
| `fixedCornerOperator_mul` | theorem (proved) | internal |
| `star_fixedCornerOperator_doubleCoset` | theorem (proved) | internal |
| `apply_comm_of_commute` | theorem (proved) | internal |
| `inner_apply_right_eq` | theorem (proved) | internal |
| `fixedTranslate`, `coe_fixedTranslate_apply` | definition, theorem (proved) | internal |
| `star_fixedTranslate` | theorem (proved) | internal |
| `fixedCornerOperator_commute_fixedTranslate` | theorem (proved) | internal |
| `fixedIn_irreducible` | theorem (proved) | internal |
| `exists_cornerCharacter_of_isIrreducibleSubrepresentation` | theorem (proved) | Schur's lemma (Folland, Theorem 3.5(a)) applied as described below |

## Setting and notation

`G` is a group with a topology making it a topological group, a Borel measurable structure, a
Haar measure `μ`, an open subgroup `K` and a proof `hK` that `K` is compact. The theorems
`inner_cornerAction_doubleCoset`, `star_fixedCornerOperator_doubleCoset`, `fixedIn_irreducible`
and `exists_cornerCharacter_of_isIrreducibleSubrepresentation` also assume `[T2Space G]`. `E` is
a complex inner product space, assumed complete from `cornerAction_smoothPart_mem` on. For a
representation `ρ` of `G` on `E`, `hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫ = ⟪x, y⟫` says that `ρ` preserves
the inner product.

The corner algebra acts on the smooth part of `ρ` through the Library's `cornerAction`
(`Langlands.Representation.Hecke.CornerAction`): an element `f` sends a `K`-fixed smooth vector
`x` to the integral `∫ f(g) ρ(g) x dμ(g)` of the Library's integrated action. A double coset
element `HeckeAlgebra.Corner.doubleCoset K hK μ g` is the function `μ(K)⁻¹ · 1_{K g K}`
(`TestFunction.doubleCosetSet K g` is the set `K g K`).

For a closed subspace `P`, the space `P^K` is `Langlands.Analysis.fixedIn ρ P (K : Set G)`: the
vectors of `P` fixed by every `ρ k`, `k ∈ K`. It is closed (`Langlands.Analysis.isClosed_fixedIn`),
hence a Hilbert space.

## Statements

*Integrals and norms.*

- `toSmoothFixed K ρ v hv`: a vector `v` with `ρ k v = v` for `k ∈ K` as a `K`-fixed vector of the
  smooth part `smoothPart ρ` (it is smooth, because its stabilizer contains the open subgroup `K`);
  `coe_toSmoothFixed` says that its underlying vector is `v`. Conversely `smoothFixed_fixed`: the
  underlying vector of a `K`-fixed vector of the smooth part is fixed by every `ρ k`, `k ∈ K`.
- `inner_cornerAction_smoothPart μ K hK ρ f x y`: `⟪y, f · x⟫ = ∫ f(g) ⟪y, ρ g x⟫ dμ(g)`, where
  `f · x` is the corner action. This is `integratedAction_dual` for the linear form `⟪y, ·⟫`.
- `corner_integrable`: every element of the corner algebra is integrable, being continuous with
  compact support.
- `norm_map_of_inner_map_map ρ hρ g v`: `‖ρ g v‖ = ‖v‖`.
- `norm_cornerAction_smoothPart_le μ K hK ρ hρ f x`: `‖f · x‖ ≤ (∫ ‖f‖ dμ) ‖x‖`. Proof: by
  `inner_cornerAction_smoothPart` with `y = f · x` and the bound `‖⟪y, ρ g x⟫‖ ≤ ‖y‖ ‖x‖`,
  `‖y‖² ≤ (∫ ‖f‖ dμ) ‖x‖ ‖y‖`.
- `cornerAction_smoothPart_mem μ K hK ρ hPc hPinv f x hx`: if `P` is closed and `ρ`-invariant
  and `x ∈ P`, then `f · x ∈ P`. Proof: `P = Pᗮᗮ`, and for `y ∈ Pᗮ` the integrand
  `f(g) ⟪y, ρ g x⟫` vanishes identically.
- `measureReal_doubleCosetSet_pos μ K hK g`: `0 < μ(K g K)` (as a real number). The double coset
  is open and nonempty, so of positive Haar measure, and compact, so of finite measure.
- `inner_cornerAction_doubleCoset μ K hK ρ hρ g x hy`: for `y` fixed by `K`,
  `⟪y, (doubleCoset g) · x⟫ = μ(K)⁻¹ μ(K g K) ⟪y, ρ g x⟫`. Proof: for `h = a g b` with `a, b ∈ K`,
  `⟪y, ρ h x⟫ = ⟪y, ρ a (ρ g x)⟫ = ⟪ρ a⁻¹ y, ρ g x⟫ = ⟪y, ρ g x⟫`, using `ρ b x = x`, the
  invariance of the inner product and `ρ a⁻¹ y = y`. So the integrand is the constant
  `μ(K)⁻¹ ⟪y, ρ g x⟫` on `K g K` and `0` off it.

*Operators on `P^K`*, for `E` complete, `P` closed and `ρ`-invariant (`hPc`, `hPinv`).

- `fixedInToSmoothFixed K ρ P`: the linear map from `P^K` to the `K`-fixed vectors of the smooth
  part, by `toSmoothFixed`.
- `fixedCornerOperator μ K hK ρ hρ hPc hPinv f`: the corner action of `f` on `P^K`, as a bounded
  operator of norm at most `∫ ‖f‖ dμ` (it maps `P^K` into `P^K` by `cornerAction_smoothPart_mem`
  and `smoothFixed_fixed`); `coe_fixedCornerOperator_apply` and
  `fixedInToSmoothFixed_fixedCornerOperator` identify it with `cornerAction`.
- `fixedCornerOperator_mul`: `fixedCornerOperator (f₁ * f₂)` is the product of the operators of
  `f₁` and `f₂`, because `cornerAction` is an algebra homomorphism.
- `star_fixedCornerOperator_doubleCoset μ K hK ρ hρ hPc hPinv g`: the adjoint of the operator of
  `doubleCoset g` on `P^K` is `μ(K g K) / μ(K g⁻¹ K)` times the operator of `doubleCoset g⁻¹`.
  Proof: for `x, y ∈ P^K`, `inner_cornerAction_doubleCoset` gives
  `⟪x, (doubleCoset g) · y⟫ = μ(K)⁻¹ μ(K g K) ⟪x, ρ g y⟫` and
  `⟪(doubleCoset g⁻¹) · x, y⟫ = μ(K)⁻¹ μ(K g⁻¹ K) ⟪ρ g⁻¹ x, y⟫ = μ(K)⁻¹ μ(K g⁻¹ K) ⟪x, ρ g y⟫`;
  the ratio of the two real constants is `μ(K g K) / μ(K g⁻¹ K)`, with `μ(K g⁻¹ K) > 0` by
  `measureReal_doubleCosetSet_pos`. For a unimodular group the ratio is `1`; the theorem does
  not need it.

*The translations commuting with `ι`.* Now `σ` is a representation of a group `A` on `E`
preserving the inner product (`hσ`), `ι : G →* A`, and `P` is closed and `σ`-invariant; the
representation of `G` is `σ.comp ι`, so `P^K = fixedIn (σ.comp ι) P (K : Set G)`.

- `apply_comm_of_commute σ ι hb g z`: if `b` commutes with every `ι g`, then
  `σ (ι g) (σ b z) = σ b (σ (ι g) z)`.
- `inner_apply_right_eq σ hσ a y z`: `⟪y, σ a z⟫ = ⟪σ a⁻¹ y, z⟫`.
- `fixedTranslate K σ ι hσ hPinv b hb`: for `b` commuting with the image of `ι`, the restriction of
  `σ b` to `P^K`, a bounded operator of norm at most `1` (`σ b` maps `P^K` into itself by
  `apply_comm_of_commute`); `coe_fixedTranslate_apply` identifies its values.
- `star_fixedTranslate`: its adjoint is `fixedTranslate` of `b⁻¹`, by `inner_apply_right_eq`.
- `fixedCornerOperator_commute_fixedTranslate`: the operators `fixedCornerOperator f` and
  `fixedTranslate b` commute. Proof: pairing with any `y ∈ E`, both sides become
  `∫ f(g) ⟪σ b⁻¹ y, σ (ι g) v⟫ dμ(g)`, by `inner_cornerAction_smoothPart`,
  `inner_apply_right_eq` and `apply_comm_of_commute`.

*Invariant subspaces of `P^K` and the character.* Here `hgen : ∀ a, ∃ b, (∀ g, Commute b (ι g)) ∧ ∃ g, a = b * ι g`.

- `fixedIn_irreducible μ K hK σ ι hσ hgen hPc hPinv hPirr W hWc hWop hWtr`: let `P` be closed and
  `σ`-invariant with no closed `σ`-invariant subspace other than `0` and `P` (`hPirr`). A closed
  subspace `W` of `P^K` invariant under the operators of all double cosets `doubleCoset g`
  (`hWop`) and under all `fixedTranslate b` (`hWtr`) is `⊥` or `⊤`.
- `exists_cornerCharacter_of_isIrreducibleSubrepresentation μ K hK σ ι hσ hgen hcomm hP hx`: if
  the corner algebra is commutative (`hcomm : ∀ f₁ f₂, f₁ * f₂ = f₂ * f₁`),
  `Langlands.Analysis.IsIrreducibleSubrepresentation σ P` holds (`P` is closed, nonzero and
  `σ`-invariant, and its only closed `σ`-invariant subspaces are `0` and `P`), and some nonzero
  `x ∈ P` lies in `fixedVectors (σ.comp ι) K.toSubgroup`, then there is a `ℂ`-algebra
  homomorphism `χ` from the corner algebra to `ℂ` such that `P` contains the underlying vector of
  a nonzero `K`-fixed vector of `smoothPart (σ.comp ι)`, and
  `cornerAction μ (smoothPart (σ.comp ι)) _ K hK f x = χ f • x` for every `f` and every `K`-fixed
  vector `x` of `smoothPart (σ.comp ι)` whose underlying vector lies in `P`.

## Proof of `fixedIn_irreducible`

Let `M` be the set of the `z ∈ P` with `⟪u, σ a z⟫ = 0` for all `a ∈ A` and all `u ∈ Wᗮ`, the
orthogonal complement of `W` in `P^K`.

1. `M` is a closed subspace (an intersection of `P` with closed sets, each `σ a` being continuous),
   contained in `P`, and `σ`-invariant: `⟪u, σ a (σ a' z)⟫ = ⟪u, σ (a a') z⟫`.
2. `W ⊆ M`. Let `w ∈ W`, `u ∈ Wᗮ` and `a ∈ A`; write `a = b * ι g` by `hgen`. The vector
   `u' = σ b⁻¹ u` lies in `Wᗮ`, since for `w' ∈ W`, `⟪w', σ b⁻¹ u⟫ = ⟪σ b w', u⟫ = 0` by `hWtr`.
   By `hWop`, `(doubleCoset g) · w ∈ W`, so `0 = ⟪u', (doubleCoset g) · w⟫ =
   μ(K)⁻¹ μ(K g K) ⟪u', σ (ι g) w⟫` (`inner_cornerAction_doubleCoset`, as `u'` is `K`-fixed). The
   constant is nonzero (`measureReal_doubleCosetSet_pos`, also for `g = 1`), so
   `0 = ⟪σ b⁻¹ u, σ (ι g) w⟫ = ⟪u, σ b (σ (ι g) w)⟫ = ⟪u, σ a w⟫`.
3. By `hPirr`, `M = 0` or `M = P`. If `M = 0`, then `W = 0` by step 2. If `M = P`, every
   `u ∈ Wᗮ` lies in `P`, hence in `M`, and `a = 1` gives `⟪u, u⟫ = 0`; so `Wᗮ = 0`, and
   `W = P^K` because `W` is closed.

## Proof of `exists_cornerCharacter_of_isIrreducibleSubrepresentation`

The space `V = P^K` is a Hilbert space, nonzero by the hypothesis `hx`. Let `S₀` be the set of the
operators `fixedCornerOperator (doubleCoset g)`, `g ∈ G`, and `fixedTranslate b`, `b` commuting
with the image of `ι`, and let `S` be the set of operators `T` with `T ∈ S₀` or `T* ∈ S₀`. Then:

1. `S` is closed under adjoints, by construction.
2. `S` is irreducible: a closed subspace invariant under `S` is invariant under `S₀ ⊆ S`, so it is
   `0` or `V` by `fixedIn_irreducible`.
3. Every `fixedCornerOperator f` commutes with `S`. It commutes with the double-coset operators
   because the corner algebra is commutative (`fixedCornerOperator_mul`), and with the operators
   `fixedTranslate b` by `fixedCornerOperator_commute_fixedTranslate`. The adjoint of a
   double-coset operator is a real multiple of the operator of `doubleCoset g⁻¹`
   (`star_fixedCornerOperator_doubleCoset`), and the adjoint of `fixedTranslate b` is
   `fixedTranslate b⁻¹` (`star_fixedTranslate`). So every element of `S` is a scalar multiple
   of an element of `S₀`, and commutes with `fixedCornerOperator f`.
4. By Schur's lemma for self-adjoint sets
   (`Langlands.Analysis.exists_eq_scalar_of_commute_of_star_mem`, in
   `Langlands.Representation.Unitary.SelfAdjointCommutant`), each `fixedCornerOperator f` is
   `c f • id` for a complex number `c f`.
5. Every `K`-fixed smooth vector `x` whose underlying vector lies in `P` defines an element of `V`,
   so the corner action of `f` on `x` is `c f • x`. Applied to the nonzero vector `x₀` of `hx`
   (as a smooth vector by `toSmoothFixed`), the injectivity of `c ↦ c • x₀` and the fact that
   `cornerAction` is an algebra homomorphism show that `c` is additive, multiplicative and
   `ℂ`-linear, with `c 1 = 1`. This is the character `χ`.

## Relation to the sources

The argument is the one outlined in the Markdown page of the module
`Langlands.Automorphic.GeneralLinearL2SphericalHeckeCharacterStatement`: Schur's lemma for
unitary representations (Folland, Theorem 3.5(a)), applied to the self-adjoint set of Hecke
operators and translations away from `p` acting on the `K`-fixed vectors of `P`, with the
commutativity of the Hecke algebra (Getz–Hahn, Theorem 5.5.2) as input. This module proves it
for an abstract pair `(G, K)` and an abstract group `A`; commutativity of the corner algebra is a
hypothesis here. Two points of the implementation differ from that outline. The adjoint of a
double-coset operator is computed directly on `P^K` from the pairing formula
`inner_cornerAction_doubleCoset`, which gives a positive multiple of the operator of `K g⁻¹ K`
without assuming `G` unimodular. The dichotomy for closed invariant subspaces of `P^K`
(`fixedIn_irreducible`) is proved with the closed invariant subspace `M` of the vectors whose
translates are orthogonal to `Wᗮ`, instead of the orthogonal projection onto the `K`-fixed
vectors.

## Sources

- G. B. Folland, *A Course in Abstract Harmonic Analysis*, second edition, CRC Press, 2015.
  `folland-2015-abstract-harmonic-analysis-second`, SHA-256
  `c82467bfa77428c32d3e1a5d1cbdc11129511e0c61da2f9d8fbc717776b9e542`, Theorem 3.5 (Schur's
  lemma), p. 77 (PDF p. 90), and Proposition 3.4, pp. 76–77 (PDF pp. 89–90).
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, Springer, 2024.
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, Theorem 5.5.2, p. 147
  (PDF p. 162): the unramified Hecke algebra `C_c^∞(G(F) // K)` is commutative.
