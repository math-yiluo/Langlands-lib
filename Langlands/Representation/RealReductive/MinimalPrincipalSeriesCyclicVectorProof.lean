import Langlands.Representation.RealReductive.CyclicVectorPairingLimit
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesCyclicVectorStatement
import Langlands.Representation.RealReductive.InductionCompactContinuous
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.LanglandsClassification.NormalizedInductionCompactUnitary
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsParameterTraceDual
import Langlands.Representation.RealReductive.MinimalParabolicZeroLeviCompact

/-!
# A cyclic vector of a minimal principal series deep in the positive chamber

Proof of `MinimalPrincipalSeriesCyclicVectorStatement` (Wallach 1988, 5.3.1–5.3.4 and 5.4.2,
printed pp. 144–150). Let `μ = Re ν - ρ`, with trace dual `H_μ` in the open positive chamber,
and `b_m = exp(m H_μ)`. For a smooth `K`-finite vector `x` with continuous representative `ψ`
and a continuous covariant `χ`, the pairing `⟪π_ν(b_m) x, x_χ⟫` is a nonzero multiple of an
integral converging to `⟪x, Λ_{χ(1)}⟫`, where `Λ_w` is the vector of the opposite-cell limit
function of `w`. A vector `x` with `⟪x, Λ_{w₀}⟫ ≠ 0` exists by density of the smooth `K`-finite
vectors. If the closed span `V` of `π_ν(G) x` were proper, the values at `1` of the continuous
covariant functions with vectors in `V^⊥` would form a nonzero `M`-invariant subspace of the
irreducible `σ`, hence all of it, and would contain `w₀`, forcing `⟪x, Λ_{w₀}⟫ = 0`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Topology Filter Langlands.FiniteVectors
open scoped InnerProductSpace

namespace Langlands.RealReductive

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- A vector is orthogonal to the span of a family exactly when it is orthogonal to each
member. -/
theorem mem_orthogonal_span_range_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} (f : ι → E) (z : E) :
    z ∈ (Submodule.span ℂ (Set.range f))ᗮ ↔ ∀ i, ⟪f i, z⟫_ℂ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩), fun h u hu => ?_⟩
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}

theorem normalizedInductionRep_mul_apply (g h : G) (x : P.normalizedInductionSpace σ ν) :
    P.normalizedInductionRep σ ν (g * h) x =
      P.normalizedInductionRep σ ν g (P.normalizedInductionRep σ ν h x) := by
  rw [map_mul]
  rfl

theorem normalizedInductionRep_mul_inv_apply (g : G) (x : P.normalizedInductionSpace σ ν) :
    P.normalizedInductionRep σ ν g (P.normalizedInductionRep σ ν g⁻¹ x) = x := by
  rw [← normalizedInductionRep_mul_apply, mul_inv_cancel, map_one]
  rfl

/-- Elements of `K` act unitarily. -/
theorem inner_normalizedInductionRep_compact (k : R.maximalCompact)
    (x y : P.normalizedInductionSpace σ ν) :
    ⟪P.normalizedInductionRep σ ν k x, P.normalizedInductionRep σ ν k y⟫_ℂ = ⟪x, y⟫_ℂ :=
  normalizedInductionCompactUnitary (R := R) P σ ν k x y

/-- The orthogonal complement of a `K`-invariant subspace is `K`-invariant. -/
theorem compact_mem_orthogonal {W : Submodule ℂ (P.normalizedInductionSpace σ ν)}
    (hW : ∀ k : R.maximalCompact, ∀ x ∈ W, P.normalizedInductionRep σ ν k x ∈ W)
    (k : R.maximalCompact) {z : P.normalizedInductionSpace σ ν} (hz : z ∈ Wᗮ) :
    P.normalizedInductionRep σ ν k z ∈ Wᗮ := by
  rw [Submodule.mem_orthogonal] at hz ⊢
  intro u hu
  rw [← normalizedInductionRep_mul_inv_apply (k : G) u, inner_normalizedInductionRep_compact]
  exact hz _ (hW k⁻¹ u hu)

/-- The orthogonal projection onto a `K`-invariant closed subspace commutes with `K`. -/
theorem starProjection_normalizedInductionRep_compact
    {W : Submodule ℂ (P.normalizedInductionSpace σ ν)} [W.HasOrthogonalProjection]
    (hW : ∀ k : R.maximalCompact, ∀ x ∈ W, P.normalizedInductionRep σ ν k x ∈ W)
    (k : R.maximalCompact) (y : P.normalizedInductionSpace σ ν) :
    W.starProjection (P.normalizedInductionRep σ ν k y) =
      P.normalizedInductionRep σ ν k (W.starProjection y) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hW k _ (W.starProjection_apply_mem y)) fun z hz => ?_
  rw [← map_sub, ← normalizedInductionRep_mul_inv_apply (k : G) z,
    inner_normalizedInductionRep_compact]
  exact Submodule.starProjection_inner_eq_zero (K := W) y _ (hW k⁻¹ z hz)

variable (σ ν) in
/-- **A nonzero closed `K`-invariant subspace contains the vector of a continuous covariant
function not vanishing at `1`.** The orthogonal projection of a smooth `K`-finite vector is
`K`-finite, so it has a continuous covariant representative; a left translate by an element of
`K` moves a point where it does not vanish to `1`. -/
theorem exists_continuous_mem_of_ne_bot {W : Submodule ℂ (P.normalizedInductionSpace σ ν)}
    (hWc : IsClosed (W : Set (P.normalizedInductionSpace σ ν)))
    (hW : ∀ k : R.maximalCompact, ∀ x ∈ W, P.normalizedInductionRep σ ν k x ∈ W)
    (hW0 : W ≠ ⊥) :
    ∃ (χ : C(R.maximalCompact, σ.Space)) (hχ : P.IsCompactCovariant σ χ),
      P.compactPictureVector ν hχ ∈ W ∧ χ 1 ≠ 0 := by
  have : CompleteSpace W := hWc.completeSpace_coe
  obtain ⟨w₀, hw₀W, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  have hex : ∃ y ∈ harishChandraSpace R
      (HilbertRepresentation.toFrechet (P.normalizedInduction σ ν)), W.starProjection y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hd := dense_harishChandraSpace R
      (HilbertRepresentation.toFrechet (P.normalizedInduction σ ν))
    have hcl : IsClosed {y : P.normalizedInductionSpace σ ν | W.starProjection y = 0} :=
      isClosed_eq (W.starProjection).continuous continuous_const
    have hQ : W.starProjection w₀ = 0 :=
      hcl.closure_subset_iff.mpr (fun y hy => hcon y hy) (hd w₀)
    rw [(Submodule.starProjection_eq_self_iff (K := W)).mpr hw₀W] at hQ
    exact hw₀ hQ
  obtain ⟨y, hy, hQy⟩ := hex
  let ρK : Representation ℂ R.maximalCompact (P.normalizedInductionSpace σ ν) :=
    (Langlands.Archimedean.linearRepresentation (P.normalizedInductionRep σ ν)).comp
      R.maximalCompact.subtype
  have hyfin : IsFiniteVector ρK y := HarishChandraSpace.kFinite hy
  have hmap : (orbitSpan ρK y).map (W.starProjection :
      P.normalizedInductionSpace σ ν →L[ℂ] P.normalizedInductionSpace σ ν).toLinearMap =
        orbitSpan ρK (W.starProjection y) := by
    unfold orbitSpan
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    funext k
    exact starProjection_normalizedInductionRep_compact hW k y
  have hfin : IsFiniteVector ρK (W.starProjection y) := by
    have : Module.Finite ℂ (orbitSpan ρK y) := hyfin
    change Module.Finite ℂ (orbitSpan ρK (W.starProjection y))
    rw [← hmap]
    infer_instance
  obtain ⟨ψ, hψeq, hψ⟩ := P.exists_continuousMap_toLp_of_compactFinite σ ν _ hfin
  have hψv : P.compactPictureVector ν hψ = W.starProjection y := Subtype.ext hψeq
  have hψ0 : ∃ k₀, ψ k₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hQy
    rw [← hψv]
    apply Subtype.ext
    rw [coe_compactPictureVector, show ψ = 0 from ContinuousMap.ext hcon, map_zero]
    rfl
  obtain ⟨k₀, hk₀⟩ := hψ0
  refine ⟨P.compactTranslate ν ((k₀⁻¹ : R.maximalCompact) : G) hψ,
    P.isCompactCovariant_compactTranslate _ hψ, ?_, ?_⟩
  · rw [← normalizedInductionRep_compactPictureVector, hψv]
    exact hW k₀⁻¹ _ (W.starProjection_apply_mem y)
  · rw [compactTranslate_apply_compact, inv_inv, mul_one]
    exact hk₀

variable (σ ν) in
/-- **Every value at `1` is attained inside a nonzero closed `K`-invariant subspace.** For
irreducible `σ`, the values at `1` of the continuous covariant functions whose vectors lie in a
nonzero closed `K`-invariant subspace `W` form a nonzero `M`-invariant subspace of `σ`, hence
all of `σ`. -/
theorem exists_continuous_mem_apply_one_eq (hP : P.IsMinimal) (hirr : σ.IsIrreducible)
    [FiniteDimensional ℂ σ.Space] {W : Submodule ℂ (P.normalizedInductionSpace σ ν)}
    (hWc : IsClosed (W : Set (P.normalizedInductionSpace σ ν)))
    (hW : ∀ k : R.maximalCompact, ∀ x ∈ W, P.normalizedInductionRep σ ν k x ∈ W)
    (hW0 : W ≠ ⊥) (w : σ.Space) :
    ∃ (χ : C(R.maximalCompact, σ.Space)) (hχ : P.IsCompactCovariant σ χ),
      P.compactPictureVector ν hχ ∈ W ∧ χ 1 = w := by
  have hcovadd : ∀ {χ₁ χ₂ : C(R.maximalCompact, σ.Space)}, P.IsCompactCovariant σ χ₁ →
      P.IsCompactCovariant σ χ₂ → P.IsCompactCovariant σ ⇑(χ₁ + χ₂) :=
    fun h₁ h₂ k m hk hm => by
      simp only [ContinuousMap.add_apply, h₁ k m hk hm, h₂ k m hk hm, map_add]
  have hcovsmul : ∀ (c : ℂ) {χ : C(R.maximalCompact, σ.Space)}, P.IsCompactCovariant σ χ →
      P.IsCompactCovariant σ ⇑(c • χ) :=
    fun c _ h k m hk hm => by
      simp only [ContinuousMap.smul_apply, h k m hk hm, map_smul]
  have hcov0 : P.IsCompactCovariant σ ⇑(0 : C(R.maximalCompact, σ.Space)) :=
    fun k m hk hm => by simp only [ContinuousMap.zero_apply, map_zero]
  let T : Submodule ℂ σ.Space :=
    { carrier := {w | ∃ (χ : C(R.maximalCompact, σ.Space)) (hχ : P.IsCompactCovariant σ χ),
        P.compactPictureVector ν hχ ∈ W ∧ χ 1 = w}
      add_mem' := by
        rintro _ _ ⟨χ₁, h₁, m₁, rfl⟩ ⟨χ₂, h₂, m₂, rfl⟩
        refine ⟨χ₁ + χ₂, hcovadd h₁ h₂, ?_, rfl⟩
        convert W.add_mem m₁ m₂ using 1
        exact Subtype.ext (map_add _ _ _)
      zero_mem' := by
        refine ⟨0, hcov0, ?_, rfl⟩
        convert W.zero_mem using 1
        exact Subtype.ext (map_zero _)
      smul_mem' := by
        rintro c _ ⟨χ, h, m, rfl⟩
        refine ⟨c • χ, hcovsmul c h, ?_, rfl⟩
        convert W.smul_mem c m using 1
        exact Subtype.ext (map_smul _ _ _) }
  have hTinv : ∀ g : P.zeroLeviSubgroup, ∀ w ∈ T, σ.action g w ∈ T := by
    rintro g _ ⟨χ, hχ, hm, rfl⟩
    have hgK : (g : G) ∈ R.maximalCompact := P.mem_maximalCompact_of_mem_zeroLeviSubgroup hP g.2
    refine ⟨P.compactTranslate ν (g : G) hχ, P.isCompactCovariant_compactTranslate _ hχ, ?_, ?_⟩
    · rw [← normalizedInductionRep_compactPictureVector]
      exact hW ⟨g, hgK⟩ _ hm
    · have h1 := P.compactTranslate_apply_compact (ν := ν) ⟨(g : G), hgK⟩ hχ 1
      have h2 := hχ 1 (g : G)⁻¹ (R.maximalCompact.inv_mem hgK) (P.zeroLeviSubgroup.inv_mem g.2)
      have e1 : (⟨(g : G), hgK⟩ : R.maximalCompact)⁻¹ * 1 =
          1 * ⟨(g : G)⁻¹, R.maximalCompact.inv_mem hgK⟩ := Subtype.ext (by simp)
      have e2 : (⟨(g : G)⁻¹, P.zeroLeviSubgroup.inv_mem g.2⟩ : P.zeroLeviSubgroup)⁻¹ = g :=
        Subtype.ext (by simp)
      refine h1.trans ?_
      rw [e1, h2, e2]
  have hTne : T ≠ ⊥ := by
    obtain ⟨χ₁, hχ₁, hm₁, h1⟩ := P.exists_continuous_mem_of_ne_bot σ ν hWc hW hW0
    intro hT
    have hmem : χ₁ 1 ∈ T := ⟨χ₁, hχ₁, hm₁, rfl⟩
    rw [hT, Submodule.mem_bot] at hmem
    exact h1 hmem
  have hTtop : T = ⊤ := (hirr.2 T T.closed_of_finiteDimensional hTinv).resolve_left hTne
  have hw : w ∈ T := hTtop ▸ Submodule.mem_top
  exact hw

variable (σ ν) in
/-- A nonzero vector is not orthogonal to all smooth `K`-finite vectors, since these are
dense. -/
theorem exists_mem_harishChandraSpace_inner_ne_zero {Λ : P.normalizedInductionSpace σ ν}
    (hΛ0 : Λ ≠ 0) :
    ∃ x : P.normalizedInductionSpace σ ν,
      x ∈ harishChandraSpace R (HilbertRepresentation.toFrechet (P.normalizedInduction σ ν)) ∧
        ⟪x, Λ⟫_ℂ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hd' := dense_harishChandraSpace R
    (HilbertRepresentation.toFrechet (P.normalizedInduction σ ν))
  have hcl : IsClosed {y : P.normalizedInductionSpace σ ν | innerSL ℂ Λ y = 0} :=
    isClosed_eq (innerSL ℂ Λ).continuous continuous_const
  have hall : innerSL ℂ Λ Λ = 0 := hcl.closure_subset_iff.mpr (fun y hy => by
      change innerSL ℂ Λ y = 0
      rw [innerSL_apply_apply]
      exact inner_eq_zero_symm.mp (hcon y hy)) (hd' Λ)
  rw [innerSL_apply_apply] at hall
  exact hΛ0 (inner_self_eq_zero.mp hall)

variable (σ ν) in
/-- A smooth `K`-finite vector is the vector of a continuous covariant function. -/
theorem exists_compactPictureVector_eq_of_mem {x : P.normalizedInductionSpace σ ν}
    (hx : x ∈ harishChandraSpace R (HilbertRepresentation.toFrechet (P.normalizedInduction σ ν))) :
    ∃ (ψ : C(R.maximalCompact, σ.Space)) (hψ : P.IsCompactCovariant σ ψ),
      P.compactPictureVector ν hψ = x := by
  let ρK : Representation ℂ R.maximalCompact (P.normalizedInductionSpace σ ν) :=
    (Langlands.Archimedean.linearRepresentation (P.normalizedInductionRep σ ν)).comp
      R.maximalCompact.subtype
  have hxfin : IsFiniteVector ρK x := HarishChandraSpace.kFinite hx
  obtain ⟨ψ, hψrest⟩ := P.exists_continuousMap_toLp_of_compactFinite σ ν x hxfin
  exact ⟨ψ, hψrest.2, Subtype.ext hψrest.1⟩

set_option maxHeartbeats 800000 in
/-- **A vector pairing nontrivially with the opposite-cell limit vector is cyclic.** If
`⟪x, Λ_{w₀}⟫ ≠ 0` for the vector `Λ_{w₀}` of the opposite-cell limit function of a vector
`w₀` of the irreducible `σ`, then the `G`-span of `x` is dense: otherwise its orthogonal
complement is a nonzero closed `K`-invariant subspace, so it contains the vector of a continuous
covariant `χ` with `χ(1) = w₀`, all pairings `⟪π_ν(b_m) x, x_χ⟫` vanish, and their limit
`⟪x, Λ_{w₀}⟫` would vanish too. -/
theorem topologicalClosure_span_eq_top_of_inner_ne_zero (hR : R.IsInnerType)
    (hP : P.IsMinimal) (hσ : σ.IsUnitary) (hirr : σ.IsIrreducible) [FiniteDimensional ℂ σ.Space]
    {μ : Module.Dual ℝ P.splitPart}
    (hlam : ∀ X, μ X = -(P.hermitianDualExponent ν X).re - P.rho X) {Hμ : P.splitPart}
    (hμ : P.IsTraceDual μ Hμ) (hH : ∀ α ∈ P.positiveRoots, 0 < α Hμ) {w₀ : σ.Space}
    {Λ : P.normalizedInductionSpace σ ν}
    (hΛ : ((Λ : Lp σ.Space 2 R.maximalCompactHaar) : R.maximalCompact → σ.Space)
      =ᵐ[R.maximalCompactHaar] fun k => P.oppositeLimit σ (P.hermitianDualExponent ν) w₀ k)
    {ψ : C(R.maximalCompact, σ.Space)} (hψ : P.IsCompactCovariant σ ψ)
    {x : P.normalizedInductionSpace σ ν} (hxψ : P.compactPictureVector ν hψ = x)
    (hxΛ : ⟪x, Λ⟫_ℂ ≠ 0) :
    (Submodule.span ℂ (Set.range fun g : G =>
      P.normalizedInductionRep σ ν g x)).topologicalClosure = ⊤ := by
  let S : Submodule ℂ (P.normalizedInductionSpace σ ν) :=
    Submodule.span ℂ (Set.range fun g : G => P.normalizedInductionRep σ ν g x)
  have hmemS : ∀ z, z ∈ Sᗮ ↔ ∀ g : G, ⟪P.normalizedInductionRep σ ν g x, z⟫_ℂ = 0 :=
    fun z => mem_orthogonal_span_range_iff _ z
  suffices hS : Sᗮ = ⊥ by
    have h := Submodule.orthogonal_orthogonal_eq_closure S
    rw [hS, Submodule.bot_orthogonal_eq_top] at h
    exact h.symm
  by_contra hS0
  -- `S^⊥` is `K`-invariant
  have hSinv : ∀ k : R.maximalCompact, ∀ z ∈ Sᗮ, P.normalizedInductionRep σ ν k z ∈ Sᗮ := by
    intro k z hz
    rw [hmemS] at hz ⊢
    intro g
    have e : P.normalizedInductionRep σ ν g x = P.normalizedInductionRep σ ν k
        (P.normalizedInductionRep σ ν ((k : G)⁻¹ * g) x) :=
      (congrArg (fun h : G => P.normalizedInductionRep σ ν h x)
        (mul_inv_cancel_left (k : G) g).symm).trans
        (normalizedInductionRep_mul_apply (k : G) ((k : G)⁻¹ * g) x)
    rw [e, inner_normalizedInductionRep_compact]
    exact hz _
  -- a continuous covariant `χ` with `χ(1) = w₀` and vector in `S^⊥`
  obtain ⟨χ, hχ, hmχ, hχ1⟩ := P.exists_continuous_mem_apply_one_eq σ ν hP hirr
    (Submodule.isClosed_orthogonal S) hSinv hS0 w₀
  -- the integrals along the flow vanish
  have hzero : ∀ m : ℕ, ∫ k : R.maximalCompact,
      ⟪ψ k, P.compactExtension σ (P.hermitianDualExponent ν) χ (P.splitFlow Hμ k m)⟫_ℂ
        ∂R.maximalCompactHaar = 0 := by
    intro m
    have h := P.inner_normalizedInductionRep_splitPartExp hR hσ ν hψ hχ Hμ m
    rw [hxψ, (hmemS _).mp hmχ] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Complex.exp_ne_zero _)
  have hlim := P.tendsto_integral_inner_compactExtension_splitFlow hR hP hσ hlam hμ hH ψ hχ
  simp only [hzero] at hlim
  have hint0 := tendsto_nhds_unique tendsto_const_nhds hlim
  -- but this limit is `⟪x, Λ⟫`
  apply hxΛ
  rw [← hxψ, Submodule.coe_inner, coe_compactPictureVector, L2.inner_def, hint0, hχ1]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := R.maximalCompactHaar) (𝕜 := ℂ) ψ, hΛ]
    with k hk1 hk2
  rw [hk1, hk2]

variable (σ ν) in
set_option maxHeartbeats 800000 in
/-- **A cyclic smooth `K`-finite vector of a minimal principal series deep in the positive
chamber**, on the Hilbert space of the induced representation. -/
theorem exists_cyclicVector_of_positive (hR : R.IsInnerType) (hP : P.IsMinimal)
    (hσ : σ.IsUnitary) (hirr : σ.IsIrreducible) [FiniteDimensional ℂ σ.Space]
    (hd : ν - ComplexDual.ofReal (P := P) P.rho ∈ P.positiveConeTranslate 0) :
    ∃ x ∈ harishChandraSpace R (HilbertRepresentation.toFrechet (P.normalizedInduction σ ν)),
      (Submodule.span ℂ
        (Set.range fun g : G => P.normalizedInductionRep σ ν g x)).topologicalClosure = ⊤ := by
  -- the trace dual `H_μ` of `μ = Re ν - ρ = -Re λ - ρ`, where `λ = -ν̄`
  let μ : Module.Dual ℝ P.splitPart :=
    Complex.reLm.comp (show P.splitPart →ₗ[ℝ] ℂ from ν) - P.rho
  have hlam : ∀ X, μ X = -(P.hermitianDualExponent ν X).re - P.rho X := fun X => by
    change (ν X).re - P.rho X = _
    simp [hermitianDualExponent_apply]
  obtain ⟨Hμ, hHμ, hH⟩ := positiveLanglandsParameterTraceDual (R := R) P _ hd
  have hμ : P.IsTraceDual μ Hμ := fun X => by
    rw [hHμ X]
    rfl
  by_cases hV : ∀ y : P.normalizedInductionSpace σ ν, y = 0
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [eq_top_iff]
    intro y _
    rw [hV y]
    exact Submodule.zero_mem _
  push Not at hV
  obtain ⟨y₀, hy₀⟩ := hV
  -- a continuous covariant `χ₀` with `χ₀(1) ≠ 0`
  obtain ⟨χ₀, hχ₀, -, hχ₀1⟩ := P.exists_continuous_mem_of_ne_bot σ ν (W := ⊤)
    (by rw [Submodule.top_coe]; exact isClosed_univ) (fun _ _ _ => Submodule.mem_top)
    (by
      have : Nontrivial (P.normalizedInductionSpace σ ν) := ⟨⟨y₀, 0, hy₀⟩⟩
      exact top_ne_bot)
  -- the opposite-cell limit vector `Λ` of `χ₀(1)`
  obtain ⟨Λ, hΛ⟩ := P.exists_vector_ae_eq_oppositeLimit hR hP hσ hlam hμ hH ν hχ₀
  have hΛ0 : Λ ≠ 0 := fun h =>
    P.ne_zero_of_ae_eq_oppositeLimit hP _ hχ₀1 hΛ (by rw [h]; rfl)
  -- a smooth `K`-finite `x` with `⟪x, Λ⟫ ≠ 0`, which is then cyclic
  obtain ⟨x, hx, hxΛ⟩ := P.exists_mem_harishChandraSpace_inner_ne_zero σ ν hΛ0
  obtain ⟨ψ, hψ, hxψ⟩ := P.exists_compactPictureVector_eq_of_mem σ ν hx
  exact ⟨x, hx, P.topologicalClosure_span_eq_top_of_inner_ne_zero hR hP hσ hirr hlam hμ hH hΛ hψ
    hxψ hxΛ⟩

end ParabolicPair

/-- **The cyclic vector of a minimal principal series deep in the positive chamber.** -/
theorem minimalPrincipalSeriesCyclicVector :
    MinimalPrincipalSeriesCyclicVectorStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR P hP d hd
  have := d.finiteDimensional
  exact P.exists_cyclicVector_of_positive d.inducing d.exponent hR hP d.unitary d.irreducible hd

end Langlands.RealReductive
