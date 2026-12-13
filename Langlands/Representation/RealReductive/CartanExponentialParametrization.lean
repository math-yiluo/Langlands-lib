import Langlands.Representation.RealReductive.CartanOppositeProduct
import Langlands.Representation.Archimedean.HarishChandraExponentialDifferential
import Langlands.Representation.Archimedean.HarishChandraCartanExponentialSpectrum
import Langlands.Algebra.ComplexifiedCartanForm
import Langlands.Representation.Archimedean.HarishChandraRegularFixedCartan
import Langlands.Algebra.HarishChandra.HarishChandraMap

/-! # The exponential on an abelian Cartan subalgebra -/

noncomputable section

set_option autoImplicit false

open Langlands.Algebra.HarishChandra Langlands.Geometry.Manifold Module Filter Function
open scoped Classical Topology ContDiff Manifold TensorProduct

namespace Langlands.Archimedean

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

open private Langlands.Geometry.Manifold.conjugation_oneParameter
  Langlands.Geometry.Manifold.hasMFDerivAt_mul_at_one from
  Langlands.Geometry.Manifold.BoundarylessConjugationSlice

set_option backward.isDefEq.respectTransparency false in
/-- The exponential is additive into the group on commuting directions. -/
theorem boundarylessExponential_add_of_lie_eq_zero (X Y : 𝔤) (hXY : ⁅X, Y⁆ = 0) :
    boundarylessExponential (G := G) I (X + Y) =
      boundarylessExponential I X * boundarylessExponential I Y := by
  let γ (v : 𝔤) (t : ℝ) := boundarylessOneParameterSubgroup v (Multiplicative.ofAdd t)
  have hzero (v : 𝔤) : γ v 0 = 1 := (boundarylessOneParameterSubgroup v).map_one
  have hadd (v : 𝔤) (s t : ℝ) : γ v (s + t) = γ v s * γ v t :=
    (boundarylessOneParameterSubgroup v).map_mul (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)
  have hcomm (s t : ℝ) : γ X s * γ Y t = γ Y t * γ X s := by
    have h : γ X s * γ Y t * (γ X s)⁻¹ = γ (groupTangentConjugation I (γ X s) Y) t :=
      Langlands.Geometry.Manifold.conjugation_oneParameter I _ _ _
    rw [show groupTangentConjugation I (γ X s) Y = Y from
      groupTangentConjugation_boundarylessOneParameterSubgroup_apply_eq_self I X Y s hXY] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  let c (t : ℝ) := γ X t * γ Y t
  have hc0 : c 0 = 1 := by simp [c, hzero]
  have hder (v : 𝔤) : HasMFDerivAt 𝓘(ℝ, ℝ) I (γ v) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v : E)) := by
    have h := isMIntegralCurve_boundarylessOneParameterSubgroup v 0
    change HasMFDerivAt _ _ (γ v) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField v (γ v 0))) at h
    rwa [hzero, mulInvariantVectorField_one] at h
  have hd := Langlands.Geometry.Manifold.hasMFDerivAt_mul_at_one I (hder X) (hder Y) (hzero X) (hzero Y)
  have hc : IsMIntegralCurve c (mulInvariantVectorField (X + Y)) := by
    intro t
    have ht : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => s - t) t (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
    have hd' := (mdifferentiableAt_mul_left («I» := I) (a := c t) (b := c 0)).hasMFDerivAt.comp 0 hd
    have dh := (show HasMFDerivAt _ _ _ (t - t) _ from (sub_self t).symm ▸ hd').comp (f := fun s => s - t) t ht
    have he : (fun x => c t * x) ∘ c ∘ (fun s => s - t) = c := by
      funext s
      simp only [comp_apply, c]
      have hsum (v : 𝔤) : γ v s = γ v t * γ v (s - t) := by rw [← hadd, add_sub_cancel]
      rw [hsum X, hsum Y, mul_assoc (γ X t), ← mul_assoc (γ Y t), ← hcomm]
      simp only [mul_assoc]
    change HasMFDerivAt _ _ ((fun x => c t * x) ∘ c ∘ (fun s => s - t)) t _ at dh
    rw [he] at dh
    refine dh.congr_mfderiv ?_
    rw [sub_self, hc0]
    apply ContinuousLinearMap.ext
    intro r
    let A : E →L[ℝ] E := mfderiv I I (fun x => c t * x) 1
    let s : ℝ := r
    change A (s • (X : E) + s • (Y : E)) = s • A ((X : E) + (Y : E))
    rw [← smul_add, map_smul]
  have hv : ContMDiff I (ModelWithCorners.tangent I) 1 (fun z : G =>
      (⟨z, mulInvariantVectorField (X + Y) z⟩ : TangentBundle I G)) :=
    (contMDiff_mulInvariantVectorField (X + Y)).of_le (by simp)
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv
    (isMIntegralCurve_boundarylessOneParameterSubgroup (X + Y)) hc
    ((hzero _).trans hc0.symm)) 1

open LieModule

variable (C : LieSubalgebra ℝ (GroupLieAlgebra (𝓘(ℝ, E)) G))
private abbrev cartanModel : Submodule ℝ E := C.toSubmodule

private local instance : NormedAddCommGroup C := inferInstanceAs (NormedAddCommGroup (cartanModel C))
private local instance : NormedSpace ℝ C := inferInstanceAs (NormedSpace ℝ (cartanModel C))


/-- The exponential parametrization of a real Cartan in group model coordinates. -/
def cartanExponentialParam (x : C) : G := boundarylessExponential I (x : 𝔤)

theorem contMDiff_cartanExponentialParam : ContMDiff 𝓘(ℝ, C) I ∞ (cartanExponentialParam C) :=
  (contMDiff_boundarylessExponential (G := G) I).comp (cartanModel C).subtypeL.contDiff.contMDiff

theorem cartanExponentialParam_zero : cartanExponentialParam C 0 = 1 :=
  boundarylessExponential_zero I

theorem cartanExponentialParam_add [IsLieAbelian C] (x y : C) :
    cartanExponentialParam C (x + y) = cartanExponentialParam C x * cartanExponentialParam C y :=
  boundarylessExponential_add_of_lie_eq_zero x.val y.val
    (congrArg Subtype.val (trivial_lie_zero C C x y))

theorem baseChange_sliceTangent_cartanExponentialParam (v : ℂ ⊗[ℝ] C) :
    (sliceTangent (cartanExponentialParam C)).toLinearMap.baseChange ℂ v =
      (C.complexificationEquiv v : 𝔤ℂ) := by
  let j : C →L[ℝ] E := (cartanModel C).subtypeL
  have hd : HasMFDerivAt 𝓘(ℝ, C) I (cartanExponentialParam C) 0 j := by
    have h : HasMFDerivAt I I (boundarylessExponential (G := G) I) (j 0)
        (ContinuousLinearMap.id ℝ E) := by rw [map_zero]; exact hasMFDerivAt_boundarylessExponential_zero I
    exact h.comp 0 j.hasFDerivAt.hasMFDerivAt
  have he : (sliceTangent (cartanExponentialParam C)).toLinearMap.baseChange ℂ =
      C.complexification.toSubmodule.subtype.comp C.complexificationEquiv.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c x
    rw [LinearMap.baseChange_tmul, ContinuousLinearMap.coe_coe, sliceTangent, hd.mfderiv]
    rfl
  exact LinearMap.congr_fun he v

theorem cartan_le_fixed_cartanExponentialParam [IsLieAbelian C] (b : G)
    (hb : C ≤ realAdjointFixedSubalgebra I b) (x : C) :
    C ≤ realAdjointFixedSubalgebra I (b * cartanExponentialParam C x) := by
  intro v hv
  have hfix : groupTangentConjugation I b v = v := sub_eq_zero.mp (LinearMap.mem_ker.mp (hb hv))
  change groupTangentConjugation I (b * cartanExponentialParam C x) v - v = 0
  rw [groupTangentConjugation_mul]
  change groupTangentConjugation I b (groupTangentConjugation I
    (boundarylessOneParameterSubgroup x.val (Multiplicative.ofAdd 1)) v) - v = 0
  rw [groupTangentConjugation_boundarylessOneParameterSubgroup_apply_eq_self I x.val v 1
    (congrArg Subtype.val (trivial_lie_zero C C x ⟨v, hv⟩)), hfix, sub_self]

open Langlands.Algebra LieAlgebra MeasureTheory

private def sortedCartanBasis {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {H : LieSubalgebra ℂ L} {X : H} (B : SortedWeightBasis H X) :
    CartanWeightBasis H (Fin B.n) := by
  let w (i) := weightForm (weightSpace_ne_bot_of_mem (B.mem i) (B.b.ne_zero i))
  let W : WeightBasis H := ⟨B.n, B.b, w, B.mem, fun i j hi he => B.line i j hi
    (congrArg DFunLike.coe he)⟩
  refine ⟨B.b, w, B.mem, fun i j hi he => B.line i j ?_ (congrArg DFunLike.coe he), ?_⟩
  · exact fun hz => hi (LinearMap.ext (congrFun hz))
  · intro α _ hα
    obtain ⟨i, hi⟩ := W.exists_index hα
    exact ⟨i, LinearMap.ext (congrFun hi)⟩

local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤ℂ)

set_option maxHeartbeats 1500000 in
/-- Local Weyl bound along the translate of the exponential of any toral
subalgebra of full rank fixed pointwise by the base element. -/
theorem exists_bound_cartanExponentialParam [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (hclass : IsHarishChandraClass (G := G) I) (b : G)
    (hb : C ≤ realAdjointFixedSubalgebra I b) (hC : IsToralLieSubalgebra C)
    (hd : finrank ℝ C = LieAlgebra.rank ℝ 𝔤)
    {ξ : Z → ℂ} {Θ : G → ℂ} (hΘ : HasRegularEigenfunctionGerms Θ ξ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x in 𝓝 (0 : C), IsHarishChandraRegular I (b * cartanExponentialParam C x) →
      Real.sqrt |(shiftedAdjointCharpoly I (b * cartanExponentialParam C x)).coeff
        (adjointGeneralizedFixedDimension I (b * cartanExponentialParam C x))| *
          ‖Θ (b * cartanExponentialParam C x)‖ ≤ M := by
  let : HasCentralRadical ℝ 𝔤 := (hasCentralRadical_iff ℝ 𝔤).mpr hclass.1
  let : HasCentralRadical ℂ 𝔤ℂ :=
    LieCentralRadical.hasCentralRadical_baseChange_restrictScalars (k := ℝ) (F := ℝ) (K := ℂ) (L := 𝔤)
  let : IsLieAbelian C := ⟨hC.1⟩
  let : C.complexification.IsCartanSubalgebra := LieSubalgebra.isCartanSubalgebra_complexification
    (isCartanSubalgebra_of_isToral_of_finrank_eq_rank C hC hd) inferInstance
  have hR := cartanRootDecomposition C.complexification
  have hS : IsSplitCartan C.complexification :=
    ⟨hR.abelian, hR.span_weights, hR.zero_weight, hR.finrank_weight, fun α hn hw => by
      obtain ⟨e, he, f, hf, H, heq⟩ := hR.exists_opposite α hn hw
      exact ⟨e, he, f, hf, H, heq⟩, hR.reduced⟩
  obtain ⟨W⟩ := hS.nonempty_weightBasis
  obtain ⟨X, hX⟩ := W.exists_isRealRegular
  obtain ⟨B⟩ := hS.nonempty_sortedWeightBasis hX
  let c := sortedCartanBasis B
  let a := c.fixedAutomorphismEigenvalue (complexAdjointLieEquiv I b)
  have ha := c.fixedAutomorphismEigenvalue_ne_zero (complexAdjointLieEquiv I b) hR
    (complexAdjointLieEquiv_eq_self_of_mem_complexification I b hb)
  refine exists_bound_shiftedAdjoint_cartanSlice B hS hX ?_ (cartanExponentialParam C)
    (contMDiff_cartanExponentialParam C) (cartanExponentialParam_zero C)
    (cartanExponentialParam_add C) C.complexificationEquiv
    (baseChange_sliceTangent_cartanExponentialParam C) b a ha ?_ ?_ hΘ
  · intro g hg
    rw [adjointGeneralizedFixedDimension_eq_lieRank_of_isHarishChandraRegular I hclass μ hg,
      C.finrank_complexification, hd]
  · intro x
    exact complexAdjointLieEquiv_eq_self_of_mem_complexification I _
      (cartan_le_fixed_cartanExponentialParam C b hb x)
  · intro x i
    have hmat := complexAdjointMatrixInBasis_mul_boundarylessExponential_eq_diagonal I b hb hR c x
    rw [complexAdjointMatrixInBasis_apply] at hmat
    change complexGroupAdjoint I (b * boundarylessExponential I (x : 𝔤)) (c.basis i) =
      cartanExponentialAdjointEigenvalue I b c x i • c.basis i
    apply c.basis.repr.injective
    ext j
    have hh := congrArg (fun M => M j i) hmat
    simp only [LinearMap.toMatrix_apply] at hh
    rw [hh]
    by_cases h : j = i
    · subst j
      simp
    · simp [h]

end Langlands.Archimedean
