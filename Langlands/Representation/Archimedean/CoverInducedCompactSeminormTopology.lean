import Langlands.Representation.Archimedean.CoverCompactSmoothSeminorm
import Langlands.Representation.Archimedean.CoverIwasawa
import Langlands.Representation.Archimedean.HolomorphicInducedFamily

/-! # Continuity of left seminorms on the induced compact picture -/

set_option autoImplicit false

noncomputable section

open Function Multiplicative Topology Langlands.Analysis Langlands.RealReductive

namespace Langlands.Archimedean

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E]
  (p : E →* G) (hp : IsFiniteCentralCover p) (P : ParabolicPair R)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (σ : P.coverM p →* (V →L[ℂ] V))

local notation "K" => R.coverMaximalCompact p
local notation "𝔨" => R.realKAlgebra
local notation "γ" => R.compactOneParameter p
local notation "Γ" => R.coverOneParameter p

private theorem inducedSmooth_rightDerivatives {ν : P.ComplexDual}
    (F : P.inducedSmooth p σ ν) :
    (∀ w, Continuous (iteratedRightDerivative Γ w F.val)) ∧
      ∀ X w g, HasDerivAt
        (fun t : ℝ => iteratedRightDerivative Γ w F.val (g * Γ X (ofAdd t)))
        (iteratedRightDerivative Γ (X :: w) F.val g) 0 := by
  obtain ⟨D, hD₀, hc, hD⟩ := F.property.1
  have he (w : List R.lieAlgebra) : iteratedRightDerivative Γ w F.val = D w := by
    induction w with
    | nil => exact hD₀.symm
    | cons X w ih =>
      funext g
      simpa only [iteratedRightDerivative, rightDerivative, ih] using (hD X w g).deriv
  exact ⟨fun w => he w ▸ hc w, fun X w g => by
    simpa only [he] using hD X w g⟩

private def inducedSmoothCompactDerivative {ν : P.ComplexDual}
    (F : P.inducedSmooth p σ ν) (w : List 𝔨) : C(K, V) :=
  ⟨fun k => iteratedRightDerivative Γ (w.map (fun X : 𝔨 => (X : R.lieAlgebra))) F.val (k : E),
    ((inducedSmooth_rightDerivatives p P σ F).1 _).comp continuous_subtype_val⟩

variable [IsTopologicalGroup E]

include hp in
private theorem inducedSmoothCompactDerivative_hasDerivAt {ν : P.ComplexDual}
    (F : P.inducedSmooth p σ ν) (X : 𝔨) (w : List 𝔨) (k : K) :
    HasDerivAt
      (fun t : ℝ => inducedSmoothCompactDerivative p P σ F w (k * γ X (ofAdd t)))
      (inducedSmoothCompactDerivative p P σ F (X :: w) k) 0 := by
  simpa only [inducedSmoothCompactDerivative, ContinuousMap.coe_mk, Subgroup.coe_mul,
    R.coe_compactOneParameter p hp, List.map_cons] using
    (inducedSmooth_rightDerivatives p P σ F).2 (X : R.lieAlgebra)
      (w.map (fun Y : 𝔨 => (Y : R.lieAlgebra))) (k : E)

include hp in
private theorem inducedCompactRestriction_mem_compactSmooth {ν : P.ComplexDual}
    (F : P.inducedSmooth p σ ν) : inducedCompactRestriction p P σ ν F ∈ P.compactSmooth p σ := by
  refine ⟨⟨fun w => inducedSmoothCompactDerivative p P σ F w, rfl, fun w =>
    (inducedSmoothCompactDerivative p P σ F w).continuous,
    inducedSmoothCompactDerivative_hasDerivAt p hp P σ F⟩, ?_⟩
  intro k m hk hm
  have h := F.property.2 (k : E) ⟨m, hm⟩ 0 1
  change F.val ((k : E) * m) = σ (⟨m, hm⟩ : P.coverM p)⁻¹ (F.val k)
  simpa only [P.coverA_zero p hp, Subgroup.coe_one, mul_one, map_zero,
    Complex.ofReal_zero, add_zero, neg_zero, Complex.exp_zero, one_smul] using h

/-- Regard an element of the common induced compact carrier as a smooth compact section. -/
def inducedFamilyToCompactSmooth : InducedFamilyCompactPicture p P σ →ₗ[ℂ] P.compactSmooth p σ where
  toFun v := ⟨v.toFun p P σ, by
    obtain ⟨F, hF⟩ := v.property
    change inducedCompactRestriction p P σ 0 F = v.toFun p P σ at hF
    rw [← hF]
    exact inducedCompactRestriction_mem_compactSmooth p hp P σ F⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp] theorem inducedFamilyToCompactSmooth_apply (v : InducedFamilyCompactPicture p P σ) (k : K) :
    (inducedFamilyToCompactSmooth p hp P σ v).val k = v k := rfl

variable [CompactSpace (R.coverMaximalCompact p)]

private theorem continuous_coverCompactLeftDerivativeOfBasis {d : ℕ}
    (b : Module.Basis (Fin d) ℝ 𝔨) (X : 𝔨) :
    Continuous (R.coverCompactLeftDerivativeOfBasis (V := V) p hp b X) := by
  let L : (Fin d → C(K, V)) →ₗ[ℝ] C(K, V) :=
    { toFun := R.coverCompactLeftDerivativeOfBasis p hp b X
      map_add' := fun u v => by
        ext k
        simp [RealReductiveGroup.coverCompactLeftDerivativeOfBasis, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        apply ContinuousMap.ext
        intro k
        change (∑ i, b.equivFun (R.coverCompactAdjoint p k⁻¹ X) i • (c • u i k)) =
          c • ∑ i, b.equivFun (R.coverCompactAdjoint p k⁻¹ X) i • u i k
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _ }
  obtain ⟨B, hB, h⟩ := R.norm_coverCompactLeftDerivativeOfBasis_le (V := V) p hp b X
  apply (L.mkContinuous (B * d) fun u => ?_).continuous
  refine (h u).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using Pi.sum_norm_apply_le_norm u) hB

private def inducedSmoothCompactCoordinate (w : List R.lieAlgebra)
    (F : P.inducedSmooth p σ 0) : UniformFun K V :=
  UniformFun.ofFun (fun k : K => iteratedRightDerivative Γ w F.val (k : E))

local instance : TopologicalSpace ↥(P.inducedSmooth p σ 0) :=
  ⨅ w : List R.lieAlgebra, TopologicalSpace.induced
    (inducedSmoothCompactCoordinate p P σ w) inferInstance

omit [IsTopologicalGroup E] in
private theorem continuous_inducedSmoothCompactDerivative (w : List 𝔨) :
    Continuous (fun F : P.inducedSmooth p σ 0 => inducedSmoothCompactDerivative p P σ F w) := by
  apply (BoundedContinuousFunction.isEmbedding_coeFn.comp
    (ContinuousMap.isometryEquivBoundedOfCompact (α := K) (β := V)).isometry.isEmbedding).continuous_iff.mpr
  change Continuous (inducedSmoothCompactCoordinate p P σ (w.map (fun X : 𝔨 => (X : R.lieAlgebra))))
  exact continuous_iInf_dom (i := w.map (fun X : 𝔨 => (X : R.lieAlgebra))) continuous_induced_dom

private theorem continuous_inducedSmoothCompactMixedDerivative (l w : List 𝔨) :
    Continuous (fun F : P.inducedSmooth p σ 0 => R.coverCompactMixedDerivative p hp
      (Module.finBasis ℝ 𝔨) (inducedSmoothCompactDerivative p P σ F) l w) := by
  induction l generalizing w with
  | nil => exact continuous_inducedSmoothCompactDerivative p P σ w
  | cons X l ih =>
    exact (continuous_coverCompactLeftDerivativeOfBasis (V := V) p hp (Module.finBasis ℝ 𝔨) X).comp
      (continuous_pi fun i => ih ((Module.finBasis ℝ 𝔨) i :: w))

variable [CompleteSpace V]

/-- Left word differentiation is continuous for the common induced compact topology. -/
theorem continuous_inducedFamilyCompactLeftWord (w : List 𝔨) :
    Continuous (fun v =>
      P.compactSmoothLeftWord p σ hp w (inducedFamilyToCompactSmooth p hp P σ v)) := by
  let restrict : P.inducedSmooth p σ 0 → InducedFamilyCompactPicture p P σ :=
    (inducedCompactRestriction p P σ 0).rangeRestrict
  change Continuous[TopologicalSpace.coinduced restrict inferInstance,
    (inferInstance : TopologicalSpace C(K, V))] _
  apply continuous_coinduced_dom.mpr
  apply (continuous_inducedSmoothCompactMixedDerivative p hp P σ w []).congr
  intro F
  let D := inducedSmoothCompactDerivative p P σ F
  have hD (X : 𝔨) (v : List 𝔨) :
      HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (ofAdd t)) (D v)) (D (X :: v)) 0 :=
    hasDerivAt_compactRightTranslate (γ X) (R.continuous_compactOneParameter p hp X)
      _ _ (inducedSmoothCompactDerivative_hasDerivAt p hp P σ F X v)
  exact R.eq_coverCompactLeftWordDerivative_of_family p
    (fun l => R.coverCompactMixedDerivative p hp (Module.finBasis ℝ 𝔨) D l [])
    (fun X l => R.hasDerivAt_coverCompactLeftTranslate_mixed p hp (Module.finBasis ℝ 𝔨) D hD l X []) w

/-- Every finite compact left seminorm is continuous in the induced compact topology. -/
theorem continuous_inducedFamilyCompactLeftSeminorm {d : ℕ} (b : Module.Basis (Fin d) ℝ 𝔨)
    (m : ℕ) :
    Continuous (fun v =>
      P.compactSmoothLeftSeminorm p σ hp b m (inducedFamilyToCompactSmooth p hp P σ v)) := by
  simp only [P.compactSmoothLeftSeminorm_apply p σ hp]
  exact continuous_finsetSum _ fun w _ =>
    (continuous_inducedFamilyCompactLeftWord p hp P σ (w.map b)).norm

end Langlands.Archimedean
