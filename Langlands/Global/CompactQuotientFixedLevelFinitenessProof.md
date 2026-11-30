# Proof: finitely many irreducible summands of fixed level and archimedean type on a compact `[G]`

Module `Langlands.Global.CompactQuotientFixedLevelFinitenessProof`. The theorem
`Langlands.Global.RestrictionSplitCentre.compactQuotientFixedLevelFiniteness` proves
`CompactQuotientFixedLevelFinitenessStatement` (module
`Langlands.Global.CompactQuotientFixedLevelFinitenessStatement`). The notation is that of the
statement's Markdown: `R` is the right regular representation of `G(𝔸_F)` on `L²([G])`,
`g_f = AdelicGroupPoints.finite F G g` and `g_∞ = AdelicGroupPoints.infinite F G g` are the
finite and archimedean components of `g ∈ G(𝔸_F)`, and `ofFinite`, `ofInfinite` are the two
inclusions into `G(𝔸_F)`.

## Route

The proof does not follow the argument sketched in the statement's Markdown (archimedean slices
of `[G]/K`, arithmetic subgroups, finite multiplicities on each slice, and the tensor
factorization of the members). It uses three facts instead.

1. In each counted member `P i`, Schur's lemma turns the given copy of `σ` into an isometric
   `G(F_∞)`-equivariant copy of `σ` consisting of `L`-fixed vectors. Evaluating all these copies
   at one unit vector `v₀ ∈ H` gives unit vectors `e_i ∈ P i` that `R(g)` moves by exactly
   `‖σ(g_∞) v₀ - v₀‖` whenever `g_f ∈ L`.
2. For a nonnegative continuous kernel `k` of mass one supported where `g_f ∈ L` and
   `‖σ(g_∞) v₀ - v₀‖ < 1/2`, the integrated operator `R(k)` moves each `e_i` by at most `1/2`, so
   `‖R(k) e_i‖ ≥ 1/2`. Since `[G]` is compact, `R(k)` is Hilbert–Schmidt, hence compact.
3. The `e_i` are orthonormal, as the members are pairwise orthogonal, and a compact operator
   cannot stay bounded below on an infinite orthonormal family.

The finiteness therefore comes from a single compact operator; neither a compact open subgroup
inside `L` nor the decomposition of `L²` of arithmetic quotients is used.

## General lemmas (namespace `Langlands.Analysis`)

**`finite_of_isCompactOperator_orthonormal`.** Let `T` be a compact operator on a complex
Hilbert space `E`, `e : J → E` an orthonormal family and `δ > 0` with `δ ≤ ‖T (e j)‖` for every
`j`. Then `J` is finite. *Proof.* If `J` is infinite, choose an injective sequence `u_n` of
members of the family. The vectors `T u_n` lie in the closure of the image of the closed unit
ball, which is compact (`IsCompactOperator.isCompact_closure_image_closedBall`), so a subsequence
`T u_{φ(n)}` converges to some `y`. Bessel's inequality (`Orthonormal.inner_products_summable`)
gives `⟪u_n, z⟫ → 0` for every `z`. With `z = T* y` this gives
`⟪T u_{φ(n)}, y⟫ = ⟪u_{φ(n)}, T* y⟫ → 0`, while `⟪T u_{φ(n)}, y⟫ → ⟪y, y⟫`. Hence `y = 0`, so
`‖T u_{φ(n)}‖ → 0`, contradicting `‖T u_{φ(n)}‖ ≥ δ`.

**`starProjection_comm_of_invariant`.** Let `V` be a subspace with an orthogonal projection
`p_V`, `U` an operator preserving inner products, and `U'` an operator with `U (U' y) = y`, both
mapping `V` into `V`. Then `p_V (U x) = U (p_V x)`. *Proof.* `U (p_V x) ∈ V`, and for `w ∈ V`,
`⟪U x - U (p_V x), w⟫ = ⟪U (x - p_V x), U (U' w)⟫ = ⟪x - p_V x, U' w⟫ = 0` because `U' w ∈ V`.
The characterization `Submodule.eq_starProjection_of_mem_of_inner_eq_zero` concludes.

**`exists_norm_eq_mul_of_invariant_inner` (Schur normalization).** Let `ρ : Γ →* (H →L[ℂ] H)` be
a representation of a group on a complex Hilbert space that preserves inner products and is
topologically irreducible (`Langlands.Archimedean.IsTopologicallyIrreducible`: `H ≠ 0` and the
only closed invariant subspaces are `0` and `H`). Let `A : H →L[ℂ] E` be a nonzero bounded
operator into a complex Hilbert space with `⟪A (ρ g v), A (ρ g w)⟫ = ⟪A v, A w⟫`. Then there is
`r > 0` with `‖A v‖ = r ‖v‖` for every `v`. *Proof.* Put `B = A* A`, so `⟪B v, w⟫ = ⟪A v, A w⟫`.
The invariance of this form and the unitarity of `ρ g` show that `B` commutes with every `ρ g`.
The Library's Schur lemma `Langlands.Archimedean.exists_eq_scalar_of_unitary_commute` gives
`B = c · id`, so `‖A v‖² = ⟪B v, v⟫ = (Re c) ‖v‖²`. As `A ≠ 0`, `Re c > 0`; take `r = √(Re c)`.

## One normalized vector in each member

**`exists_fixedLevel_vector`** (namespace `Langlands.Global.RestrictionSplitCentre`) is stated
for an arbitrary representation `π : G(𝔸_F) →* (Y →L[ℂ] Y)` on a complex Hilbert space `Y`
preserving inner products. Its hypotheses: `V ⊆ Y` is a closed `π`-invariant subspace whose only
closed `π`-invariant subspaces are `0` and `V`; `x ∈ V` is nonzero and fixed by `π (ofFinite b)`
for `b ∈ L`; `ρ` is a topologically irreducible representation of `G(F_∞)` on `H` preserving
inner products; and `f : H → Y` is a linear isometry with values in `V` and
`f (ρ a v) = π (ofInfinite a) (f v)`. Its conclusion: for every `v₀ ∈ H` there is `e ∈ V` with
`‖e‖ = ‖v₀‖` and `‖π g e - e‖ = ‖ρ (g_∞) v₀ - v₀‖` for every `g` with `g_f ∈ L`.

*Proof.*

* Write `π_f b = π (ofFinite b)` and `π_∞ a = π (ofInfinite a)`. Every `g` is
  `ofFinite g_f · ofInfinite g_∞` (`AdelicGroupPoints.pair_projections`), and `π_f b` commutes
  with `π_∞ a` (`AdelicGroupPoints.factors_commute`).
* Let `N = {y ∈ V : π_f b y = y for all b ∈ L}`. It is a closed subspace containing `x`, and it is
  `π_∞`-invariant by the commutation. By `starProjection_comm_of_invariant` (with
  `U' = π_∞ a⁻¹`), its orthogonal projection `p_N` commutes with every `π_∞ a`.
* There are `b ∈ G(𝔸_{F,f})` and `v ∈ H` with `⟪x, π_f b (f v)⟫ ≠ 0`. Otherwise let
  `W = {y ∈ V : ⟪x, π g y⟫ = 0 for all g}`. It is a closed `π`-invariant subspace of `V`, so
  `W = 0` or `W = V`. It contains `f w` for every `w ∈ H`, because
  `π g (f w) = π_f g_f (f (ρ g_∞ w))`; choosing `w ≠ 0` (`H ≠ 0`) and using that `f` is an
  isometry rules out `W = 0`. `W = V` would put `x` in `W` and give `⟪x, x⟫ = 0`.
* Let `A = p_N ∘ π_f b ∘ f : H →L[ℂ] Y`. It takes values in `N`, and
  `A (ρ a w) = π_∞ a (A w)` because `π_f b` and `p_N` commute with `π_∞ a`. Since `π_∞ a`
  preserves inner products, `⟪A (ρ a w), A (ρ a w')⟫ = ⟪A w, A w'⟫`. As `x ∈ N` and `p_N` is
  self-adjoint, `⟪x, A v⟫ = ⟪x, π_f b (f v)⟫ ≠ 0`, so `A ≠ 0`. Schur normalization gives `r > 0`
  with `‖A w‖ = r ‖w‖`.
* Put `e = r⁻¹ A v₀ ∈ N ⊆ V`; then `‖e‖ = ‖v₀‖`. If `g_f ∈ L`, then
  `π g e = π_f g_f (π_∞ g_∞ e) = π_f g_f (r⁻¹ A (ρ g_∞ v₀)) = r⁻¹ A (ρ g_∞ v₀)`, because `A`
  takes values in `N`. So `π g e - e = r⁻¹ A (ρ g_∞ v₀ - v₀)`, whose norm is
  `‖ρ g_∞ v₀ - v₀‖`.

## The finiteness

**`finite_fixedLevel_of_mem`** proves that every set `S` of indices whose members satisfy
conditions 1 and 2 of the statement is finite. The main theorem applies it to the set of the
statement.

* If `S` is empty there is nothing to prove. Otherwise fix `i₀ ∈ S` and its isometry `f₀`. From
  `f₀ (σ a v) = R (ofInfinite a) (f₀ v)` and `‖R g y‖ = ‖y‖` (`norm_canonicalL2RightAction`),
  each `σ a` preserves norms. So `σ` defines `ρ : G(F_∞) →* (H →L[ℂ] H)`
  (`LinearMap.mkContinuous`), which preserves inner products
  (`LinearMap.norm_map_iff_inner_map_map`). `IsIrreducibleSubrepresentation σ ⊤` gives `H ≠ 0`
  and the topological irreducibility of `ρ`. Fix a unit vector `v₀ ∈ H`.
* For `i ∈ S`, `exists_fixedLevel_vector` with `Y = L²([G])`,
  `π = canonicalL2BoundedRightAction hG` (the operators `R g` as bounded operators, which
  preserve inner products by `inner_canonicalL2RightAction`) and `V = P i` gives `e_i ∈ P i` with
  `‖e_i‖ = 1` and `‖R g e_i - e_i‖ = ‖σ(g_∞) v₀ - v₀‖` whenever `g_f ∈ L`.
* The function `a ↦ ‖σ(a) v₀ - v₀‖` equals `a ↦ ‖R(ofInfinite a) (f₀ v₀) - f₀ v₀‖`, which is
  continuous by `continuous_canonicalL2RightAction_orbit`. Since `L` is open,
  `U = {g : g_f ∈ L and ‖σ(g_∞) v₀ - v₀‖ < 1/2}` is an open neighbourhood of `1` in `G(𝔸_F)`.
  Urysohn's lemma (`exists_continuousMap_one_of_isCompact_subset_isOpen`) gives a continuous
  compactly supported `φ : G(𝔸_F) → [0, 1]` with `φ(1) = 1` and support in `U`. Its integral for
  a Haar measure `dg` is positive, and `k = φ / ∫ φ dg` is nonnegative and continuous, has
  compact support in `U` and has mass one.
* Let `T = R(k)`, the operator `y ↦ ∫ k(g) R(g) y dg` (`Langlands.Analysis.integratedIsometricAction`).
  The Library theorem `Langlands.QuotientIntegration.compactQuotientIntegratedHilbertSchmidt`
  applies to the closed subgroup `canonicalRationalSubgroup F G`, the compatible measures
  (`canonicalMeasure_isCompatible`), the compactness of `[G]` and the pointwise formula for the
  right translations (`coeFn_rationalQuotientL2RightTranslate`). It shows that `T` is
  Hilbert–Schmidt, so `T` is compact
  (`Langlands.Analysis.OperatorIdeals.hilbertSchmidtCompact`).
* On the support of `k`, `g_f ∈ L`, so `‖R g e_i - e_i‖ = ‖σ(g_∞) v₀ - v₀‖ < 1/2`.
  `Langlands.Analysis.integratedIsometricAction_sub_le_of_nonnegative` (for a nonnegative
  kernel of mass one) then gives `‖T e_i - e_i‖ ≤ 1/2`, hence `‖T e_i‖ ≥ ‖e_i‖ - 1/2 = 1/2`.
* The family `(e_i)_{i ∈ S}` is orthonormal because `e_i ∈ P i` and the `P i` are pairwise
  orthogonal. `finite_of_isCompactOperator_orthonormal` with `δ = 1/2` shows that `S` is finite.

## Remarks

* The proof uses neither the continuity nor the unitarity of `σ` as a hypothesis: both follow
  from one isometric intertwiner `f₀`, as the statement's Markdown remarks.
* The comparison of the statement with Deligne–Kazhdan–Vignéras 1984, Appendix 2 is in the
  statement's Markdown. The implemented route uses neither their double coset decomposition nor
  their spaces of cusp forms on `G_S`. Its only input from the theory of `L²([G])` is the
  Hilbert–Schmidt property of the integrated operators on a compact quotient,
  `compactQuotientIntegratedHilbertSchmidt`, whose Markdown gives its sources.
