import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylShift
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlatTopology
import Langlands.Representation.RealReductive.UnitaryCoinvariantShift

/-! # Determinant coefficients and the shifted moment of a Weyl integral -/

noncomputable section
set_option autoImplicit false

namespace Langlands

open RealReductive MeasureTheory Filter Module
open scoped _root_.Topology Matrix
open private split_left from Langlands.Representation.RealReductive.UnitaryCoinvariantShift

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

namespace RealReductive.ParabolicPair

variable (P : ParabolicPair R)

theorem nilradicalCoeffDet_inv_compact (k : R.maximalCompact) :
    P.nilradicalCoeffDet (k : G)⁻¹ = P.nilradicalCoeffDet k := by
  have hC : P.nilradicalCoeffMatrix (k : G)⁻¹ = (P.nilradicalCoeffMatrix k)ᵀ := by
    ext i j
    let X : 𝔸 := P.nilradicalBasis i
    let Y : 𝔸 := P.nilradicalBasis j
    change (traceForm (R.ad (k : G)⁻¹ X) (R.dagger Y) : ℂ) =
      (traceForm (R.ad k Y) (R.dagger X) : ℂ)
    rw [R.traceForm_ad, inv_inv, R.ad_dagger_of_mem_maximalCompact k.property]
    have h := R.regularTrace_dagger (X * R.dagger (R.ad k Y))
    rw [R.dagger.apply_mul, R.dagger.apply_apply] at h
    exact congrArg Complex.ofReal h.symm
  rw [nilradicalCoeffDet, hC, Matrix.det_transpose, nilradicalCoeffDet]

theorem nilradicalCoeffDet_splitFlow (H : P.splitPart) (g : G) (t : ℝ) :
    P.nilradicalCoeffDet (P.splitFlow H g t) = P.nilradicalCoeffDet g := by
  have h := split_left (-(t • H)) (g * (P.splitPartExp (t • H) : G)⁻¹)
  rw [P.splitPartExp_neg, Subgroup.coe_inv, inv_inv, neg_neg, inv_mul_cancel_right] at h
  rwa [splitFlow, mul_assoc]

theorem nilradicalCoeffDet_opposite (n : P.coverNbar (MonoidHom.id G)) :
    P.nilradicalCoeffDet n = P.nilradicalCoeffDet 1 := by
  obtain ⟨c, hc⟩ := P.exists_positive_shiftedExponent 1
  obtain ⟨ν, hν⟩ := P.nonempty_positiveConeTranslate c
  obtain ⟨H, _, hH⟩ := hc ν hν
  have ht : Tendsto (P.splitFlow H (n : G)) atTop (𝓝 1) :=
    P.tendsto_oppositeSplitConj H hH n
  have hφ := R.continuous_of_mem_adCoeffAlgebra
    (R.adCoeffSpan_pow_le_adCoeffAlgebra _ P.nilradicalCoeffDet_mem_adCoeffSpan_pow)
  have hlim := (hφ.tendsto 1).comp ht
  simp only [Function.comp_def, P.nilradicalCoeffDet_splitFlow] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Translate of the determinant power scaled to take value one at the translating element. -/
def momentCoeff (j : ℕ) (g : G) : P.nilradicalCoeffSpace j :=
  ((P.nilradicalCoeffDet 1) ^ (2 * j))⁻¹ •
    (⟨_, P.funLeftTranslate_mem_nilradicalCoeffSpace j g⟩ : P.nilradicalCoeffSpace j)

theorem momentCoeff_apply (j : ℕ) (g x : G) :
    (P.momentCoeff j g).val x = ((P.nilradicalCoeffDet 1) ^ (2 * j))⁻¹ *
      P.nilradicalCoeffDet (g⁻¹ * x) ^ (2 * j) := rfl

@[simp] theorem momentCoeff_self (j : ℕ) (g : G) : (P.momentCoeff j g).val g = 1 := by
  rw [momentCoeff_apply, inv_mul_cancel, inv_mul_cancel₀ (pow_ne_zero _ P.nilradicalCoeffDet_one_ne_zero)]

theorem momentCoeff_of_opposite (j : ℕ) (g x : G)
    (h : g⁻¹ * x ∈ P.coverNbar (MonoidHom.id G)) : (P.momentCoeff j g).val x = 1 := by
  rw [momentCoeff_apply, show P.nilradicalCoeffDet (g⁻¹ * x) = _ from
    P.nilradicalCoeffDet_opposite ⟨_, h⟩, inv_mul_cancel₀ (pow_ne_zero _ P.nilradicalCoeffDet_one_ne_zero)]

private def coeffEval (j : ℕ) (k : R.maximalCompact) : Dual ℂ (P.nilradicalCoeffSpace j) where
  toFun f := f.val k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem span_coeffEval (j : ℕ) :
    Submodule.span ℂ (Set.range (P.coeffEval j)) = ⊤ := by
  let W := Submodule.span ℂ (Set.range (P.coeffEval j))
  have hW : W.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext g
    obtain ⟨k, s, rfl⟩ := P.exists_compact_mul_inducing g
    have hk : f.val k = 0 := (Submodule.mem_dualCoannihilator f).mp hf (P.coeffEval j k)
      (Submodule.subset_span ⟨k, rfl⟩)
    change f.val ((k : G) * s) = 0
    rw [P.mem_nilradicalCoeffSpace_mul f.property, hk, mul_zero]
  change W = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hW, Submodule.dualAnnihilator_bot]

theorem exists_momentCoeff_coordinate (j : ℕ) (L : Dual ℂ (P.nilradicalCoeffSpace j)) :
    ∃ f : P.nilradicalCoeffSpace j, ∀ k : R.maximalCompact, f.val k = L (P.momentCoeff j k) := by
  have hL : L ∈ Submodule.span ℂ (Set.range (P.coeffEval j)) := by rw [P.span_coeffEval]; trivial
  induction hL using Submodule.span_induction with
  | mem L h =>
    obtain ⟨l, rfl⟩ := h
    refine ⟨P.momentCoeff j l, fun k => ?_⟩
    change (P.momentCoeff j l).val k = (P.momentCoeff j k).val l
    have he := P.nilradicalCoeffDet_inv_compact (k⁻¹ * l)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv] at he
    rw [momentCoeff_apply, momentCoeff_apply, he]
  | zero => exact ⟨0, fun k => rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨f, hf⟩ := ha
    obtain ⟨g, hg⟩ := hb
    exact ⟨f + g, fun k => congrArg₂ (· + ·) (hf k) (hg k)⟩
  | smul c a _ ha =>
    obtain ⟨f, hf⟩ := ha
    exact ⟨c • f, fun k => congrArg (c • ·) (hf k)⟩

/-- The restriction of any basis to the compact admits a dual family in the same space
whose pointwise products with the basis sum to one. -/
theorem exists_coeff_partition (j : ℕ) {ι : Type*} [Fintype ι]
    (e : Basis ι ℂ (P.nilradicalCoeffSpace j)) :
    ∃ f : ι → P.nilradicalCoeffSpace j, ∀ k : R.maximalCompact,
      ∑ i, (e i).val k * (f i).val k = 1 := by
  choose f hf using fun i => P.exists_momentCoeff_coordinate j (e.coord i)
  refine ⟨f, fun k => ?_⟩
  have h := congrArg (P.coeffEval j k) (e.sum_repr (P.momentCoeff j k))
  rw [map_sum, show P.coeffEval j k (P.momentCoeff j k) = 1 from P.momentCoeff_self j k] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [hf i k, map_smul, mul_comm]
  rfl

end RealReductive.ParabolicPair

namespace Endoscopy.GenericIntertwining.SmoothModel

open Langlands.Archimedean

variable {P Q : ParabolicPair R} (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
  (ν : P.ComplexDual) {j : ℕ}

set_option maxHeartbeats 800000 in
/-- Multiplication by a determinant coefficient subtracts the shift from the exponent. -/
def momentMul (e : P.nilradicalCoeffSpace j) :
    P.normalizedInductionSmooth σ (ν + P.determinantShift j) →ₗ[ℂ]
      P.normalizedInductionSmooth σ ν where
  toFun F := ⟨fun g => e.val g • F.val g, by
    apply P.mem_normalizedInductionSmooth_of_covariant σ ν
    · exact (P.isSmoothAlong_of_mem_nilradicalCoeffSpace e.property).smul F.property.1
    intro g s
    rw [P.isRightCovariant_of_mem_nilradicalCoeffSpace e.property,
      P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ _ F.property,
      P.inducingRep_apply, P.inducingRep_apply, map_inv, P.splitCoord_inv,
      smul_apply, smul_apply, map_smul,
      smul_smul, smul_smul]
    let X := P.splitCoord (P.inducingLevi s)
    change (Complex.exp (P.determinantShift j X) * e.val g *
      Complex.exp ((ν + P.determinantShift j) (-X) + (P.rho (-X) : ℂ))) • _ =
      (Complex.exp (ν (-X) + (P.rho (-X) : ℂ)) * e.val g) • _
    rw [mul_right_comm, ← Complex.exp_add, map_neg, map_neg ν]
    congr 3
    change P.determinantShift j X + (-(ν X + P.determinantShift j X) + _) = _
    ring⟩
  map_add' _ _ := Subtype.ext (funext fun _ => smul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => smul_comm _ _ _)

theorem momentMul_apply (e : P.nilradicalCoeffSpace j)
    (F : P.normalizedInductionSmooth σ (ν + P.determinantShift j)) (g : G) :
    (momentMul σ ν e F).val g = e.val g • F.val g := rfl

theorem ind_momentMul (e : P.nilradicalCoeffSpace j)
    (F : P.normalizedInductionSmooth σ (ν + P.determinantShift j)) (g : G) :
    Ind P σ ν g (momentMul σ ν e F) =
      momentMul σ ν ((P.isTranslationSpace_nilradicalCoeffSpace j).op g e)
        (Ind P σ (ν + P.determinantShift j) g F) := rfl

theorem continuous_momentMul (hσ : σ.IsUnitary) (e : P.nilradicalCoeffSpace j) :
    Continuous[P.smoothInductionTopology σ (ν + P.determinantShift j),
      P.smoothInductionTopology σ ν] (momentMul σ ν e) := by
  let η := ν + P.determinantShift j
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ η) := P.smoothInductionTopology σ η
  apply ParabolicPair.continuous_smoothInduction_of_compact σ η σ ν hσ hσ
  intro k
  exact ((P.continuous_normalizedInductionCompactRestriction σ η).eval
    (continuous_const (y := k))).const_smul (e.val k)

/-- A map in the other direction with the same compact multiplier. -/
def momentLift (e : P.nilradicalCoeffSpace j) :
    P.normalizedInductionSmooth σ ν →ₗ[ℂ]
      P.normalizedInductionSmooth σ (ν + P.determinantShift j) :=
  (flatTransport σ ν (ν + P.determinantShift j)).toLinearMap.comp
    ((momentMul σ ν e).comp (flatTransport σ ν (ν + P.determinantShift j)).toLinearMap)

theorem momentLift_compact (e : P.nilradicalCoeffSpace j)
    (F : P.normalizedInductionSmooth σ ν) (k : R.maximalCompact) :
    (momentLift σ ν e F).val k = e.val k • F.val k := by
  simp only [momentLift, LinearMap.comp_apply, LinearEquiv.coe_coe, flatTransport_compact,
    momentMul_apply]

theorem continuous_momentLift (hσ : σ.IsUnitary) (e : P.nilradicalCoeffSpace j) :
    Continuous[P.smoothInductionTopology σ ν,
      P.smoothInductionTopology σ (ν + P.determinantShift j)] (momentLift σ ν e) := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
  apply ParabolicPair.continuous_smoothInduction_of_compact σ ν σ _ hσ hσ
  intro k
  exact (((P.continuous_normalizedInductionCompactRestriction σ ν).eval
    (continuous_const (y := k))).const_smul (e.val k)).congr
      fun F => (momentLift_compact σ ν e F k).symm

theorem momentLift_flatTransport (x : P.ComplexDual) (e : P.nilradicalCoeffSpace j)
    (F : P.normalizedInductionSmooth σ x) :
    momentLift σ ν e (flatTransport σ x ν F) =
      flatTransport σ (x + P.determinantShift j) (ν + P.determinantShift j)
        (momentLift σ x e F) := by
  apply ext_compact
  intro k
  rw [momentLift_compact, flatTransport_compact, flatTransport_compact, momentLift_compact]

/-- Reconstruction of every smooth section from finitely many shifted inputs. -/
theorem sum_momentMul_momentLift {ι : Type*} [Fintype ι] {e f : ι → P.nilradicalCoeffSpace j}
    (h : ∀ k : R.maximalCompact, ∑ i, (e i).val k * (f i).val k = 1)
    (F : P.normalizedInductionSmooth σ ν) :
    ∑ i, momentMul σ ν (e i) (momentLift σ ν (f i) F) = F := by
  apply ext_compact
  intro k
  rw [Submodule.coe_sum, Finset.sum_apply]
  simp only [momentMul_apply, momentLift_compact, smul_smul, ← Finset.sum_smul, h, one_smul]

namespace WeylLift

variable {σ ν} (w : WeylLift P Q)

theorem kernel_momentMul (hw : w.HasOppositeRepresentatives)
    (F : P.normalizedInductionSmooth σ (ν + P.determinantShift j)) (g : G) :
    w.kernel (momentMul σ ν (P.momentCoeff j (g * w.rep)) F) g = w.kernel F g := by
  funext z
  obtain ⟨u, rfl, hu⟩ := hw z
  rw [kernel_mk, kernel_mk, momentMul_apply, P.momentCoeff_of_opposite, one_smul]
  rwa [show (g * w.rep)⁻¹ * (g * (u : G)⁻¹ * w.rep) =
    w.rep⁻¹ * (u : G)⁻¹ * w.rep by group]

/-- The shifted integral is one moment of the unshifted operator. -/
theorem eval_momentMul [MeasurableSpace w.domain] {μ : Measure w.domain}
    (hw : w.HasOppositeRepresentatives) {J : w.Operator σ ν}
    {T : w.Operator σ (ν + P.determinantShift j)} (hJ : w.Realizes μ J) (hT : w.Realizes μ T)
    (F : P.normalizedInductionSmooth σ (ν + P.determinantShift j)) (g : G) :
    (J (momentMul σ ν (P.momentCoeff j (g * w.rep)) F)).val g = (T F).val g := by
  rw [← (hJ _ _).2, w.kernel_momentMul hw, (hT F g).2]

end WeylLift
end Endoscopy.GenericIntertwining.SmoothModel

end Langlands
