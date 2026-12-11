import Langlands.Analysis.ExponentialSubmonoid
import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Representation.RealReductive.ComplexHullExponential
import Langlands.Representation.RealReductive.RealReductiveHarishChandraClass
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalCellSupport

/-! # The compression determinant on groups of inner type -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Filter Function Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup
  MeasureTheory Set _root_.Topology
open scoped Pointwise TensorProduct

open private instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraRealTensorProductComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands
  instCompleteSpaceTensorProductRealComplex_langlands map_expUnit_includeRight
  conjugation_exp_intertwines complexAdjoint_intertwines
  from Langlands.Representation.RealReductive.InnerTypeConnectedProof

attribute [local instance] instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraRealTensorProductComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands
  instCompleteSpaceTensorProductRealComplex_langlands

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "Aℂ" => ℂ ⊗[ℝ] 𝔸
local notation "j" => (Algebra.TensorProduct.includeRight : 𝔸 →ₐ[ℝ] Aℂ)
local notation "jˣ" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom j))
local notation "W" => contractionSpace P.regularUnit⁻¹
local notation "Wℂ" => ℂ ⊗[ℝ] W

private local instance : NormedAlgebra ℚ Aℂ := NormedAlgebra.restrictScalars ℚ ℝ Aℂ

private def complexOppositeCompression : Aℂ →ₗ[ℂ] Module.End ℂ Wℂ :=
  (((Module.End.baseChangeHom ℝ ℂ W).toLinearMap).comp P.oppositeCompression).liftBaseChange ℂ

private theorem complexOppositeCompression_include (x : 𝔸) :
    P.complexOppositeCompression (j x) = (P.oppositeCompression x).baseChange ℂ := by
  rw [Algebra.TensorProduct.includeRight_apply, complexOppositeCompression,
    LinearMap.liftBaseChange_one_tmul]
  rfl

private theorem det_complexOppositeCompression_include (x : 𝔸) :
    (P.complexOppositeCompression (j x)).det =
      algebraMap ℝ ℂ (P.oppositeCompression x).det := by
  rw [P.complexOppositeCompression_include, LinearMap.det_baseChange]

private theorem exists_tensor_real_imag {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : ℂ ⊗[ℝ] V) : ∃ b c : V, x = (1 : ℂ) ⊗ₜ[ℝ] b + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] c) := by
  induction x using TensorProduct.inductionOn with
  | tmul z x =>
    refine ⟨z.re • x, z.im • x, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    congr 1
    simpa only [Complex.real_smul, mul_one, smul_eq_mul, mul_comm Complex.I] using
      (Complex.re_add_im z).symm
  | add x y hx hy =>
    obtain ⟨b, c, rfl⟩ := hx
    obtain ⟨d, e, rfl⟩ := hy
    exact ⟨b + d, c + e, by simp only [TensorProduct.tmul_add, smul_add, add_add_add_comm]⟩

private def tensorPart (f : ℂ →ₗ[ℝ] ℝ) : Aℂ →ₗ[ℝ] 𝔸 :=
  (TensorProduct.lid ℝ 𝔸).toLinearMap.comp (TensorProduct.map f LinearMap.id)

omit [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] in
private theorem tensorPart_tmul (f : ℂ →ₗ[ℝ] ℝ) (z : ℂ) (x : 𝔸) :
    tensorPart f (z ⊗ₜ[ℝ] x) = f z • x := by
  simp [tensorPart]

omit [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] in
private theorem tensor_parts_of_commute {q : 𝔸} {x : Aℂ} (hx : Commute (j q) x) :
    ∃ b c : 𝔸, x = j b + Complex.I • j c ∧ Commute q b ∧ Commute q c := by
  obtain ⟨b, c, h⟩ := exists_tensor_real_imag x
  have he : x = (1 : ℂ) ⊗ₜ[ℝ] b + Complex.I ⊗ₜ[ℝ] c := by
    rw [h, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hc := hx.eq
  rw [he, Algebra.TensorProduct.includeRight_apply, mul_add, add_mul] at hc
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at hc
  refine ⟨b, c, h, ?_, ?_⟩
  · have hb := congrArg (tensorPart Complex.reLm) hc
    change q * b = b * q
    simpa only [map_add, tensorPart_tmul, Complex.reLm_coe, Complex.one_re, Complex.I_re,
      zero_smul, one_smul, add_zero] using hb
  · have hb := congrArg (tensorPart Complex.imLm) hc
    change q * c = c * q
    simpa only [map_add, tensorPart_tmul, Complex.imLm_coe, Complex.one_im, Complex.I_im,
      zero_smul, one_smul, zero_add] using hb

private theorem complexOppositeCompression_mul_of_commute {x : Aℂ}
    (hx : Commute (j (P.regularUnit : 𝔸)) x) (y : Aℂ) :
    P.complexOppositeCompression (x * y) =
      P.complexOppositeCompression x * P.complexOppositeCompression y := by
  obtain ⟨b, c, rfl, hb, hc⟩ := tensor_parts_of_commute hx
  have hm (r : 𝔸) (hr : Commute (P.regularUnit : 𝔸) r) (y : Aℂ) :
      P.complexOppositeCompression (j r * y) =
        P.complexOppositeCompression (j r) * P.complexOppositeCompression y := by
    obtain ⟨d, e, he⟩ := exists_tensor_real_imag y
    have hd (s : 𝔸) :
        P.complexOppositeCompression (j r * j s) =
          P.complexOppositeCompression (j r) * P.complexOppositeCompression (j s) := by
      rw [← map_mul, P.complexOppositeCompression_include, P.complexOppositeCompression_include,
        P.complexOppositeCompression_include, P.oppositeCompression_mul_of_mem_convergent
          (mem_convergentConjugationSubalgebra_of_commute hr), LinearMap.baseChange_mul]
    rw [show y = j d + Complex.I • j e from he]
    rw [mul_add, mul_smul_comm, map_add, map_smul, hd, hd,
      map_add, map_smul, mul_add, mul_smul_comm]
  rw [add_mul, smul_mul_assoc, map_add, map_smul, hm b hb, hm c hc,
    map_add, map_smul, add_mul, smul_mul_assoc]

private theorem det_complexOppositeCompression_ne_zero_of_commute {u : Aℂˣ}
    (hu : Commute (j (P.regularUnit : 𝔸)) (u : Aℂ)) :
    (P.complexOppositeCompression (u : Aℂ)).det ≠ 0 := by
  have h := P.complexOppositeCompression_mul_of_commute hu (↑u⁻¹ : Aℂ)
  rw [Units.mul_inv, ← map_one j, P.complexOppositeCompression_include,
    P.oppositeCompression_one, LinearMap.baseChange_one] at h
  have hd := congrArg (fun T : Module.End ℂ Wℂ => T.det) h
  rw [map_one, map_mul] at hd
  exact fun hz => one_ne_zero (by rw [hd, hz, zero_mul])

private theorem analyticAt_det_complexOppositeCompression (a : Aℂ) :
    AnalyticAt ℂ (fun x => (P.complexOppositeCompression x).det) a := by
  classical
  let ι := Fin (Module.finrank ℂ Wℂ)
  let b := Module.finBasis ℂ Wℂ
  let entry (ij : ι × ι) : Aℂ →ₗ[ℂ] ℂ :=
    ((b.coord ij.1).comp (LinearMap.applyₗ (b ij.2))).comp P.complexOppositeCompression
  let p := (Matrix.of fun i k => MvPolynomial.X (i, k) : Matrix ι ι (MvPolynomial (ι × ι) ℂ)).det
  have hp (s : MvPolynomial (ι × ι) ℂ) :
      AnalyticAt ℂ (fun x => s.eval (fun ij => entry ij x)) a := by
    induction s using MvPolynomial.induction_on with
    | C c => simpa only [MvPolynomial.eval_C] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : Aℂ => c) a)
    | add f g hf hg => simpa only [map_add, Pi.add_def] using hf.add hg
    | mul_X f i hf =>
      simpa only [map_mul, MvPolynomial.eval_X, Pi.mul_def, LinearMap.coe_toContinuousLinearMap'] using
        (hf.mul ((entry i).toContinuousLinearMap.analyticAt a))
  have he (x : Aℂ) : p.eval (fun ij => entry ij x) = (P.complexOppositeCompression x).det := by
    dsimp only [p]
    rw [← LinearMap.det_toMatrix b, RingHom.map_det]
    congr 1
    ext i k
    simp [entry, LinearMap.toMatrix_apply, RingHom.mapMatrix_apply]
  simpa only [he] using hp p

private def realLieImage (R : RealReductiveGroup 𝔸 G) : Submodule ℝ Aℂ :=
  ((j).toLinearMap.comp R.lieAlgebra.toSubmodule.subtype).range

private def complexLieImage (R : RealReductiveGroup 𝔸 G) : Set Aℂ :=
  {x | ∃ b ∈ realLieImage R, ∃ c ∈ realLieImage R, x = b + Complex.I • c}

local notation "E₀" => realLieImage R
local notation "Eℂ" => complexLieImage R

private theorem complexLieToAmbient_mem (X : R.complexLieAlgebra) :
    R.complexLieToAmbient X ∈ (Eℂ : Set Aℂ) := by
  obtain ⟨b, c, h⟩ := exists_tensor_real_imag X
  refine ⟨j (b : 𝔸), ⟨b, rfl⟩, j (c : 𝔸), ⟨c, rfl⟩, ?_⟩
  rw [h, map_add, map_smul, R.complexLieToAmbient_tmul, R.complexLieToAmbient_tmul]
  rfl

private theorem exists_complex_exp_product_lift {U : (Module.End ℂ R.complexLieAlgebra)ˣ}
    (hU : U ∈ innerAutomorphismGroup R.complexLieAlgebra) :
    ∃ w : Aℂˣ, (w : Aℂ) ∈ exponentialSubmonoid Eℂ ∧
      (↑w⁻¹ : Aℂ) ∈ exponentialSubmonoid Eℂ ∧ ∀ Y : R.complexLieAlgebra,
        unitConjugation w (R.complexLieToAmbient Y) =
          R.complexLieToAmbient ((U : Module.End ℂ R.complexLieAlgebra) Y) := by
  have hexp (X : R.complexLieAlgebra) :
      NormedSpace.exp (R.complexLieToAmbient X) ∈ exponentialSubmonoid Eℂ :=
    Submonoid.subset_closure ⟨_, complexLieToAmbient_mem X, rfl⟩
  induction hU using Subgroup.closure_induction with
  | mem U hU =>
    obtain ⟨X, hX⟩ := hU
    refine ⟨R.complexExp X, hexp X, ?_, fun Y => ?_⟩
    · simpa only [RealReductiveGroup.complexExp, coe_expUnit_inv, map_neg] using hexp (-X)
    · rw [hX]
      exact (R.complexLieToAmbient_expAd X Y).symm
  | one => exact ⟨1, one_mem _, by rw [inv_one]; exact one_mem _, by simp⟩
  | mul U V _ _ hU hV =>
    obtain ⟨u, hu, hui, huc⟩ := hU
    obtain ⟨v, hv, hvi, hvc⟩ := hV
    refine ⟨u * v, mul_mem hu hv, ?_, fun Y => ?_⟩
    · rw [mul_inv_rev, Units.val_mul]
      exact mul_mem hvi hui
    · rw [← unitConjugation_comp, hvc, huc, Units.val_mul, Module.End.mul_apply]
  | inv U _ hU =>
    obtain ⟨u, hu, hui, huc⟩ := hU
    refine ⟨u⁻¹, hui, by rw [inv_inv]; exact hu, fun Y => ?_⟩
    have h := congrArg (unitConjugation u⁻¹)
      (huc ((↑U⁻¹ : Module.End ℂ R.complexLieAlgebra) Y))
    change unitConjugation u⁻¹ (unitConjugation u _) = _ at h
    rw [unitConjugation_inv_apply] at h
    have hY : (U : Module.End ℂ R.complexLieAlgebra)
        ((↑U⁻¹ : Module.End ℂ R.complexLieAlgebra) Y) = Y := by
      rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
    rw [hY] at h
    exact h.symm

private theorem real_exp_submonoid_le :
    exponentialSubmonoid (E₀ : Set Aℂ) ≤ MonoidHom.mrange
      ((Units.coeHom Aℂ).comp ((jˣ).comp
        (R.toUnits.comp (Subgroup.connectedComponentOfOne G).subtype))) := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨x, ⟨X, rfl⟩, rfl⟩
  refine ⟨⟨R.exp X, R.exp_mem_connectedComponentOfOne X⟩, ?_⟩
  change ((jˣ (R.toUnits (R.exp X))) : Aℂ) = _
  rw [R.toUnits_exp, map_expUnit_includeRight]
  rfl

private def realOppositeDet (g : G) : ℝ :=
  (P.oppositeCompression (R.toUnits g : 𝔸)).det

private theorem exists_realOppositeDet_ne_zero_in_connectedComponent
    (hR : R.IsInnerType) (a : G) : ∃ b ∈ connectedComponent a, P.realOppositeDet b ≠ 0 := by
  by_contra! h
  let a' : Aℂˣ := jˣ (R.toUnits a)
  let f (x : Aℂ) := (P.complexOppositeCompression ((a' : Aℂ) * x)).det
  have hf (x : Aℂ) : AnalyticAt ℂ f x :=
    AnalyticAt.comp (f := fun z : Aℂ => (a' : Aℂ) * z)
      (P.analyticAt_det_complexOppositeCompression _) (analyticAt_const.mul analyticAt_id)
  have hf₀ (x : Aℂ) (hx : x ∈ exponentialSubmonoid (E₀ : Set Aℂ)) : f x = 0 := by
    obtain ⟨b, hb⟩ := real_exp_submonoid_le hx
    have hab : a * (b : G) ∈ connectedComponent a := by
      have hmem : a * (b : G) ∈ a • connectedComponent (1 : G) := ⟨b, b.property, rfl⟩
      rwa [smul_connectedComponent, mul_one] at hmem
    change j (R.toUnits (b : G) : 𝔸) = x at hb
    change (P.complexOppositeCompression (j (R.toUnits a : 𝔸) * x)).det = 0
    rw [← hb, ← map_mul, ← Units.val_mul, ← map_mul,
      P.det_complexOppositeCompression_include]
    exact (congrArg (algebraMap ℝ ℂ) (h _ hab)).trans (map_zero _)
  obtain ⟨w, hw, _, hwc⟩ := exists_complex_exp_product_lift (hR a⁻¹)
  have haw (Y : R.complexLieAlgebra) :
      unitConjugation (a' * w) (R.complexLieToAmbient Y) = R.complexLieToAmbient Y := by
    have ha (Z : R.complexLieAlgebra) :
        unitConjugation a' (R.complexLieToAmbient Z) =
          R.complexLieToAmbient (R.complexAdjoint a Z) :=
      complexAdjoint_intertwines R a Z
    rw [← unitConjugation_comp, hwc]
    change unitConjugation a' (R.complexLieToAmbient (R.complexAdjoint a⁻¹ Y)) = _
    rw [ha, ← lieEquiv_mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hq : j (P.regularUnit : 𝔸) = NormedSpace.exp (j P.regular) :=
    congrArg Units.val (map_expUnit_includeRight P.regular)
  have hcomm : Commute (j (P.regularUnit : 𝔸)) (↑(a' * w) : Aℂ) := by
    rw [hq]
    apply Commute.exp_left
    have hh : unitConjugation (a' * w) (j P.regular) = j P.regular :=
      haw ((1 : ℂ) ⊗ₜ[ℝ] P.regularLie)
    change j P.regular * (↑(a' * w) : Aℂ) = (↑(a' * w) : Aℂ) * j P.regular
    simpa only [unitConjugation_apply, mul_assoc, Units.inv_mul, mul_one] using
      (congrArg (fun x : Aℂ => x * (↑(a' * w) : Aℂ)) hh).symm
  exact P.det_complexOppositeCompression_ne_zero_of_commute hcomm
    (eq_zero_on_exponentialSubmonoid_complex E₀ hf hf₀ (w : Aℂ) hw)

private theorem isFiniteDimensionalCoefficient_realOppositeDet :
    IsFiniteDimensionalCoefficient.{u} P.realOppositeDet := by
  classical
  let ι := Fin (Module.finrank ℝ W)
  let b := Module.finBasis ℝ W
  let entry (ik : ι × ι) : 𝔸 →ₗ[ℝ] ℝ :=
    ((b.coord ik.1).comp (LinearMap.applyₗ (b ik.2))).comp P.oppositeCompression
  let p := (Matrix.of fun i k => MvPolynomial.X (i, k) : Matrix ι ι (MvPolynomial (ι × ι) ℝ)).det
  let ρ : Representation ℝ G 𝔸 :=
    (Algebra.lmul ℝ 𝔸).toMonoidHom.comp ((Units.coeHom 𝔸).comp R.toUnits)
  have hentry (ik : ι × ι) :
      IsFiniteDimensionalCoefficient.{u} (fun g => entry ik (R.toUnits g : 𝔸)) := by
    have hρ (g : G) : ρ g 1 = (R.toUnits g : 𝔸) := mul_one _
    simpa only [hρ] using isFiniteDimensionalCoefficient_coefficient ρ 1 (entry ik)
  have he (g : G) : p.eval (fun ik => entry ik (R.toUnits g : 𝔸)) = P.realOppositeDet g := by
    dsimp only [p, realOppositeDet]
    rw [← LinearMap.det_toMatrix b, RingHom.map_det]
    congr 1
    ext i k
    simp [entry, LinearMap.toMatrix_apply, RingHom.mapMatrix_apply]
  simpa only [he] using isFiniteDimensionalCoefficient_eval _ hentry p

private theorem continuous_realOppositeDet : Continuous P.realOppositeDet := by
  classical
  let b := Module.finBasis ℝ W
  change Continuous (fun g : G => (P.oppositeCompression (R.toUnits g : 𝔸)).det)
  simp_rw [← LinearMap.det_toMatrix b]
  apply Continuous.matrix_det
  let entry i k := ((b.coord i).comp (LinearMap.applyₗ (b k))).comp P.oppositeCompression
  apply continuous_matrix
  intro i k
  simp only [LinearMap.toMatrix_apply]
  change Continuous (fun g => entry i k (R.toUnits g : 𝔸))
  exact (entry i k).continuous_of_finiteDimensional.comp
    (Units.continuous_val.comp R.isEmbedding.continuous)

section Haar

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegular]

private theorem ae_realOppositeDet_ne_zero (hR : R.IsInnerType) :
    ∀ᵐ g ∂μ, P.realOppositeDet g ≠ 0 := by
  let := R.t2Space
  let := R.locallyCompactSpace
  let : Finite (ConnectedComponents G) := R.finite_connectedComponents
  rw [ae_iff]
  have hcover : {g | ¬ P.realOppositeDet g ≠ 0} =
      ⋃ a : ConnectedComponents G, {g | ConnectedComponents.mk g = a ∧ P.realOppositeDet g = 0} := by
    ext g
    simp
  rw [hcover]
  apply measure_iUnion_null
  intro a
  refine Quotient.inductionOn' a (fun g => ?_)
  obtain ⟨b, hb, h⟩ := P.exists_realOppositeDet_ne_zero_in_connectedComponent hR g
  change μ {x | (x : ConnectedComponents G) = (g : ConnectedComponents G) ∧
    P.realOppositeDet x = 0} = 0
  simpa only [ConnectedComponents.coe_eq_coe'] using
    P.isFiniteDimensionalCoefficient_realOppositeDet.measure_zero_on_connectedComponent
      P.continuous_realOppositeDet μ hb h

/-- In a group of inner type almost every element maps into the opposite cell. -/
theorem ae_mem_range_oppositeCellMap (hR : R.IsInnerType) :
    ∀ᵐ g ∂μ, (QuotientGroup.mk g : G ⧸ P.inducingSubgroup) ∈ range P.oppositeCellMap := by
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let Q := P.ambientRegularPair
  have hS : Q.inducingSubgroup = P.inducingSubgroup :=
    congrArg (Subgroup.comap R.toUnits) P.ambientRegularPair_parabolicUnits
  have hN : Q.coverNbar (MonoidHom.id G) = P.coverNbar (MonoidHom.id G) := by
    rw [Q.coverNbar_id, P.coverNbar_id]
    ext g
    rw [← Q.oppositePair.toUnits_mem_contractUnits_iff, ← P.oppositePair.toUnits_mem_contractUnits_iff,
      P.ambientRegularPair_oppositeContractUnits]
  filter_upwards [(quasiMeasurePreserving_inv μ).ae (Q.ae_realOppositeDet_ne_zero μ hR)] with g hg
  have hd : (Q.oppositeCompression (↑(R.toUnits g)⁻¹ : 𝔸)).det ≠ 0 := by
    simpa only [realOppositeDet, map_inv] using hg
  obtain ⟨n, hn⟩ := Q.mem_range_oppositeCellMap_of_det_ne_zero
    P.isAmbientRegular_ambientRegularPair hd
  refine ⟨⟨n, hN ▸ n.property⟩, QuotientGroup.eq.mpr ?_⟩
  rw [← hS]
  exact QuotientGroup.eq.mp hn

end Haar

private theorem ae_subgroup_mem_of_ae_mem [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {K S : Subgroup G} [MeasurableSpace K] [BorelSpace K]
    (μ : Measure G) [μ.IsHaarMeasure] [SFinite μ]
    (κ : Measure K) [κ.IsMulRightInvariant] [IsFiniteMeasure κ]
    (hfactor : ∀ g : G, ∃ k : K, ∃ s : S, (k : G) * s = g)
    {U : Set G} (hU : IsOpen U) (hstable : ∀ (g : G) (s : S), g * s ∈ U → g ∈ U)
    (hfull : ∀ᵐ g ∂μ, g ∈ U) :
    ∀ᵐ k : K ∂κ, (k : G) ∈ U := by
  let p (k : K) (g : G) : Prop := (k : G) * g ∈ U
  have hmeas : MeasurableSet {x : K × G | p x.1 x.2} :=
    (hU.preimage ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)).measurableSet
  have hleft : ∀ᵐ k : K ∂κ, ∀ᵐ g ∂μ, p k g :=
    ae_of_all κ fun k => (measurePreserving_mul_left μ (k : G)).quasiMeasurePreserving.ae hfull
  have hright : ∀ᵐ g ∂μ, ∀ᵐ k : K ∂κ, p k g :=
    (Measure.ae_ae_comm (μ := κ) (ν := μ) (p := p) hmeas).mp hleft
  obtain ⟨g, hg⟩ := hright.exists
  obtain ⟨k₀, s, hks⟩ := hfactor g
  rw [← hks] at hg
  have hprod : ∀ᵐ k : K ∂κ, (↑(k * k₀) : G) ∈ U := by
    filter_upwards [hg] with k hk
    apply hstable _ s
    rw [Subgroup.coe_mul, mul_assoc]
    exact hk
  have hshift := (measurePreserving_mul_right κ k₀⁻¹).quasiMeasurePreserving.ae hprod
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hshift

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- The compact probability measure gives full measure to the opposite cell. -/
theorem ae_compact_mem_range_oppositeCellMap (hR : R.IsInnerType) :
    ∀ᵐ k : R.maximalCompact ∂R.maximalCompactHaar,
      (QuotientGroup.mk (k : G) : G ⧸ P.inducingSubgroup) ∈ range P.oppositeCellMap := by
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  let : μ.InnerRegular := by
    change (Measure.haar : Measure G).InnerRegular
    infer_instance
  let : SigmaFinite μ := by
    change SigmaFinite (Measure.haar : Measure G)
    infer_instance
  let mk (g : G) : G ⧸ P.inducingSubgroup := QuotientGroup.mk g
  let U := mk ⁻¹' range P.oppositeCellMap
  have hU : IsOpen U := P.isOpenEmbedding_oppositeCellMap.isOpen_range.preimage
    QuotientGroup.continuous_mk
  have hstable (g : G) (s : P.inducingSubgroup) (hs : g * s ∈ U) : g ∈ U := by
    have he : mk g = mk (g * s) := QuotientGroup.eq.mpr (by
      rw [inv_mul_cancel_left]
      exact s.property)
    change mk g ∈ range P.oppositeCellMap
    rw [he]
    exact hs
  have hfull : ∀ᵐ g ∂μ, g ∈ U := P.ae_mem_range_oppositeCellMap μ hR
  change ∀ᵐ k : R.maximalCompact ∂R.maximalCompactHaar, (k : G) ∈ U
  exact ae_subgroup_mem_of_ae_mem (K := R.maximalCompact) (S := P.inducingSubgroup)
    μ R.maximalCompactHaar P.exists_compact_mul_inducing hU hstable hfull

end Langlands.RealReductive.ParabolicPair
