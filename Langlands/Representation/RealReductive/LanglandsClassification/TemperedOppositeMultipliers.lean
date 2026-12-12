import Mathlib.Topology.Algebra.ProperAction.Basic
import Langlands.Representation.Archimedean.CompactRepresentativeDensity
import Langlands.Representation.Archimedean.CompactOrbitSmoothness
import Langlands.Representation.Archimedean.CoverOppositeCell
import Langlands.Representation.RealReductive.InductionMultiplication
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeGeometry

/-!
# Right `K ∩ M`-invariant multipliers and the opposite radical

Write `S = Z_G(A) N` (`ParabolicPair.inducingSubgroup`) and `N̄` for the opposite radical. This
module collects the facts about multipliers `h` on `K` that are right invariant under `K ∩ M`
(`ParabolicPair.compactInvariant`) used for the nonvanishing of the scalar opposite integral.

* `G ⧸ S` is a compact Hausdorff space, and `n̄ ↦ n̄ S` is injective on `N̄`
  (`injective_mk_coverNbar`): `N̄ ∩ Z_G(A) N = 1`.
* For `h` right invariant under `K ∩ M`, `g ↦ h(k(g))` is well defined and continuous on `G`,
  where `g = k(g) s(g)` is the chosen decomposition `G = K S` (`continuous_apply_compactPart`).
* Continuous functions on `G ⧸ S` give right invariant functions on `K` (`quotientLift`).
* Right invariant functions whose left translates span a finite-dimensional space are uniformly
  dense in the right invariant functions (`exists_finite_compactInvariant_near`): average a
  left-finite approximation over `K ∩ M` on the right.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TemperedOpposite

open MeasureTheory Langlands.Archimedean Langlands.CompactRepresentativeWeights FiniteVectors

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

section Quotient

variable (P : ParabolicPair R)

/-- The coset space `G ⧸ Z_G(A) N` is Hausdorff, since `Z_G(A) N` is closed. -/
instance t2Space_quotient_inducingSubgroup : T2Space (G ⧸ P.inducingSubgroup) :=
  haveI : IsClosed (P.inducingSubgroup : Set G) := P.isClosed_inducingSubgroup
  inferInstance

/-- The coset of `g` is the coset of its `K`-component. -/
theorem mk_compactPart (g : G) :
    (QuotientGroup.mk (P.compactPart g : G) : G ⧸ P.inducingSubgroup) = QuotientGroup.mk g := by
  conv_rhs => rw [← P.compactPart_mul_inducingPart g]
  exact (QuotientGroup.mk_mul_of_mem _ (P.inducingPart g).2).symm

/-- The coset space `G ⧸ Z_G(A) N` is compact: it is the image of `K`. -/
instance compactSpace_quotient_inducingSubgroup : CompactSpace (G ⧸ P.inducingSubgroup) := by
  refine ⟨?_⟩
  have h : Set.range (fun k : R.maximalCompact =>
      (QuotientGroup.mk (k : G) : G ⧸ P.inducingSubgroup)) = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨P.compactPart g, mk_compactPart P g⟩
  rw [← h]
  exact isCompact_range (QuotientGroup.continuous_mk.comp continuous_subtype_val)

/-- **`N̄ ∩ Z_G(A) N = 1`.** -/
theorem eq_one_of_mem_coverNbar_of_mem_inducing {g : G}
    (hn : g ∈ P.coverNbar (MonoidHom.id G)) (hs : g ∈ P.inducingSubgroup) : g = 1 := by
  apply R.toUnits_injective
  rw [map_one]
  have hn' : g ∈ P.opposite.nilradicalSubgroup := by
    rw [opposite_nilradicalSubgroup]
    exact hn
  have hu : R.toUnits g ∈ P.opposite.contractUnits :=
    P.opposite.toUnits_mem_contractUnits_iff.mpr hn'
  exact P.eq_one_of_mem_oppositeContractUnits_of_mem_parabolicUnits hu hs

/-- The orbit map `n̄ ↦ n̄ Z_G(A) N` of the opposite radical is injective. -/
theorem injective_mk_coverNbar :
    Function.Injective (fun n : P.coverNbar (MonoidHom.id G) =>
      (QuotientGroup.mk (n : G) : G ⧸ P.inducingSubgroup)) := by
  intro n₁ n₂ h
  have hs : (n₁ : G)⁻¹ * n₂ ∈ P.inducingSubgroup := QuotientGroup.eq.mp h
  have hn : (n₁ : G)⁻¹ * n₂ ∈ P.coverNbar (MonoidHom.id G) :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ n₁.2) n₂.2
  exact Subtype.ext (inv_mul_eq_one.mp (eq_one_of_mem_coverNbar_of_mem_inducing P hn hs))

theorem continuous_mk_coverNbar :
    Continuous (fun n : P.coverNbar (MonoidHom.id G) =>
      (QuotientGroup.mk (n : G) : G ⧸ P.inducingSubgroup)) :=
  QuotientGroup.continuous_mk.comp continuous_subtype_val

end Quotient

section Invariant

variable {P : ParabolicPair R}

/-- A right `K ∩ M`-invariant function takes the same value at the `K`-components of `k s` and
of `k`. -/
theorem apply_compactPart_mul {φ : R.maximalCompact → ℂ} (hφ : P.IsCompactInvariant φ)
    (k : R.maximalCompact) (s : P.inducingSubgroup) :
    φ (P.compactPart ((k : G) * s)) = φ k := by
  set g : G := (k : G) * s with hg
  let m : R.maximalCompact := k⁻¹ * P.compactPart g
  have h := P.compactPart_mul_inducingPart g
  have hm' : (m : G) = s * (P.inducingPart g : G)⁻¹ := by
    change (k : G)⁻¹ * (P.compactPart g : G) = _
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, h]
  have hm : (m : G) ∈ P.inducingSubgroup := by
    rw [hm']
    exact P.inducingSubgroup.mul_mem s.2 (P.inducingSubgroup.inv_mem (P.inducingPart g).2)
  have hmM : (m : G) ∈ P.zeroLeviSubgroup := P.mem_zeroLeviSubgroup_of_mem_inducing m.2 hm
  have hk : P.compactPart g = k * m := by
    simp only [m, mul_inv_cancel_left]
  rw [hk, hφ k m hmM]

/-- For `h` right invariant under `K ∩ M`, the function `g ↦ h(k(g))` is continuous on `G`. -/
theorem continuous_apply_compactPart {φ : R.maximalCompact → ℂ} (hφ : P.IsCompactInvariant φ)
    (hc : Continuous φ) : Continuous fun g : G => φ (P.compactPart g) := by
  refine P.isQuotientMap_compact_mul_inducing.continuous_iff.mpr ?_
  exact (hc.comp continuous_fst).congr fun p => (apply_compactPart_mul hφ p.1 p.2).symm

variable (P) in
/-- The right `K ∩ M`-invariant function `k ↦ h(k Z_G(A) N)` on `K` defined by a real
continuous function `h` on `G ⧸ Z_G(A) N`. -/
def quotientLift (h : C(G ⧸ P.inducingSubgroup, ℝ)) : C(R.maximalCompact, ℂ) :=
  ⟨fun k => (h (QuotientGroup.mk (k : G)) : ℂ),
    Complex.continuous_ofReal.comp
      (h.continuous.comp (QuotientGroup.continuous_mk.comp continuous_subtype_val))⟩

theorem quotientLift_apply (h : C(G ⧸ P.inducingSubgroup, ℝ)) (k : R.maximalCompact) :
    quotientLift P h k = (h (QuotientGroup.mk (k : G)) : ℂ) :=
  rfl

theorem quotientLift_mem_compactInvariant (h : C(G ⧸ P.inducingSubgroup, ℝ)) :
    quotientLift P h ∈ P.compactInvariant := by
  intro k m hm
  change (h (QuotientGroup.mk ((k : G) * m)) : ℂ) = h (QuotientGroup.mk (k : G))
  rw [QuotientGroup.mk_mul_of_mem _ (P.leviSubgroup_le_inducingSubgroup hm.1)]

theorem quotientLift_compactPart (h : C(G ⧸ P.inducingSubgroup, ℝ)) (g : G) :
    quotientLift P h (P.compactPart g) = (h (QuotientGroup.mk g) : ℂ) := by
  rw [quotientLift_apply, mk_compactPart P g]

end Invariant

section Average

variable (P : ParabolicPair R)

/-- An element of `K` lying in `M`, as an element of `K ∩ M`. -/
def toLeviCompact (m : R.maximalCompact) (hm : (m : G) ∈ P.zeroLeviSubgroup) :
    P.zeroLevi.maximalCompact :=
  ⟨⟨m, hm⟩, by
    rw [P.zeroLevi_maximalCompact]
    exact Subgroup.mem_subgroupOf.mpr m.2⟩

theorem zeroLeviCompactInclusion_toLeviCompact (m : R.maximalCompact)
    (hm : (m : G) ∈ P.zeroLeviSubgroup) :
    P.zeroLeviCompactInclusion (toLeviCompact P m hm) = m :=
  rfl

private theorem continuous_averageIntegrand (b : C(R.maximalCompact, ℂ)) :
    Continuous fun z : R.maximalCompact × P.zeroLevi.maximalCompact =>
      b (z.1 * P.zeroLeviCompactInclusion z.2) :=
  b.continuous.comp (continuous_fst.mul
    (P.continuous_zeroLeviCompactInclusion.comp continuous_snd))

/-- The value `∫_{K ∩ M} b(k m) dm` of the right average. -/
private def averageValue (b : C(R.maximalCompact, ℂ)) (k : R.maximalCompact) : ℂ :=
  ∫ c, b (k * P.zeroLeviCompactInclusion c) ∂P.zeroLevi.maximalCompactHaar

private theorem continuous_averageValue (b : C(R.maximalCompact, ℂ)) :
    Continuous (averageValue P b) := by
  let a : C(R.maximalCompact × P.zeroLevi.maximalCompact, ℂ) :=
    ⟨_, continuous_averageIntegrand P b⟩
  exact (compactBochnerIntegral P.zeroLevi.maximalCompactHaar).continuous.comp
    a.curry.continuous

private theorem integrable_averageIntegrand (b : C(R.maximalCompact, ℂ)) (k : R.maximalCompact) :
    Integrable (fun c => b (k * P.zeroLeviCompactInclusion c)) P.zeroLevi.maximalCompactHaar :=
  ((continuous_averageIntegrand P b).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- **The right average over `K ∩ M`**: `b ↦ (k ↦ ∫_{K ∩ M} b(k m) dm)` for the normalized Haar
measure of `K ∩ M`. -/
def rightAverage : C(R.maximalCompact, ℂ) →ₗ[ℂ] C(R.maximalCompact, ℂ) where
  toFun b := ⟨averageValue P b, continuous_averageValue P b⟩
  map_add' b b' := by
    ext k
    change (∫ c, (b (k * P.zeroLeviCompactInclusion c) + b' (k * P.zeroLeviCompactInclusion c))
      ∂P.zeroLevi.maximalCompactHaar) = _
    rw [integral_add (integrable_averageIntegrand P b k) (integrable_averageIntegrand P b' k)]
    rfl
  map_smul' t b := by
    ext k
    change (∫ c, t * b (k * P.zeroLeviCompactInclusion c) ∂P.zeroLevi.maximalCompactHaar) = _
    rw [integral_const_mul]
    rfl

theorem rightAverage_apply (b : C(R.maximalCompact, ℂ)) (k : R.maximalCompact) :
    rightAverage P b k =
      ∫ c, b (k * P.zeroLeviCompactInclusion c) ∂P.zeroLevi.maximalCompactHaar :=
  rfl

/-- The right average is right invariant under `K ∩ M`. -/
theorem rightAverage_mem_compactInvariant (b : C(R.maximalCompact, ℂ)) :
    rightAverage P b ∈ P.compactInvariant := by
  intro k m hm
  rw [rightAverage_apply, rightAverage_apply]
  have h := integral_mul_left_eq_self (μ := P.zeroLevi.maximalCompactHaar)
    (fun c => b (k * P.zeroLeviCompactInclusion c)) (toLeviCompact P m hm)
  rw [← h]
  congr 1
  funext c
  rw [map_mul P.zeroLeviCompactInclusion, zeroLeviCompactInclusion_toLeviCompact, mul_assoc]

/-- The right average fixes right invariant functions. -/
theorem rightAverage_of_mem {φ : C(R.maximalCompact, ℂ)} (hφ : φ ∈ P.compactInvariant) :
    rightAverage P φ = φ := by
  ext k
  rw [rightAverage_apply]
  have h : ∀ c : P.zeroLevi.maximalCompact, φ (k * P.zeroLeviCompactInclusion c) = φ k :=
    fun c => hφ k _ (c : P.zeroLeviSubgroup).2
  simp only [h, integral_const, probReal_univ, one_smul]

/-- The right average does not increase the uniform norm. -/
theorem norm_rightAverage_le (b : C(R.maximalCompact, ℂ)) : ‖rightAverage P b‖ ≤ ‖b‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg b)).mpr fun k => ?_
  rw [rightAverage_apply]
  have h := norm_integral_le_of_norm_le_const (μ := P.zeroLevi.maximalCompactHaar)
    (f := fun c => b (k * P.zeroLeviCompactInclusion c)) (C := ‖b‖)
    (Filter.Eventually.of_forall fun c => b.norm_coe_le_norm _)
  simpa only [probReal_univ, mul_one] using h

/-- The right average commutes with left translations. -/
theorem leftRegular_rightAverage (g : R.maximalCompact) (b : C(R.maximalCompact, ℂ)) :
    leftRegular g (rightAverage P b) = rightAverage P (leftRegular g b) := by
  ext k
  simp only [leftRegular_apply, rightAverage_apply, mul_assoc]

/-- The right average of a left-finite function is left-finite. -/
theorem isFiniteVector_rightAverage {b : C(R.maximalCompact, ℂ)}
    (hb : IsFiniteVector leftRegular b) : IsFiniteVector leftRegular (rightAverage P b) := by
  have hmap : (orbitSpan leftRegular b).map (rightAverage P) =
      orbitSpan leftRegular (rightAverage P b) := by
    rw [orbitSpan, orbitSpan, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext g
    exact (leftRegular_rightAverage P g b).symm
  change Module.Finite ℂ (orbitSpan leftRegular (rightAverage P b))
  rw [← hmap]
  have : Module.Finite ℂ (orbitSpan leftRegular b) := hb
  infer_instance

/-- **Density of left-finite right invariant functions**: every right `K ∩ M`-invariant
continuous function on `K` is a uniform limit of right invariant functions whose left translates
span a finite-dimensional space. -/
theorem exists_finite_compactInvariant_near {φ : C(R.maximalCompact, ℂ)}
    (hφ : φ ∈ P.compactInvariant) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : C(R.maximalCompact, ℂ), ψ ∈ P.compactInvariant ∧ IsFiniteVector leftRegular ψ ∧
      ‖ψ - φ‖ < δ := by
  have : T2Space G := R.t2Space
  obtain ⟨b, hb, hbφ⟩ :=
    (dense_finiteWeights_of_haar R.maximalCompactHaar).exists_dist_lt φ hδ
  refine ⟨rightAverage P b, rightAverage_mem_compactInvariant P b,
    isFiniteVector_rightAverage P hb, ?_⟩
  have h : rightAverage P b - φ = rightAverage P (b - φ) := by
    rw [map_sub, rightAverage_of_mem P hφ]
  rw [h]
  refine (norm_rightAverage_le P _).trans_lt ?_
  rw [← dist_eq_norm, dist_comm]
  exact hbφ

end Average

end Langlands.RealReductive.TemperedOpposite
