import Langlands.Representation.RealReductive.Bridge.HarrisSimilitude
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Shimura.Unitary.SimilitudeLieSplitting

/-! # The Lie algebra comparison for the Harris real similitude group -/

noncomputable section

open Langlands.Shimura Langlands.Shimura.KottwitzReal
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "B" => (ℝ ⊗[ℚ] A)
local notation "S" => SimilitudeAmbient A
local notation "σ" => D.rationalInvolution
local notation "τ" => D.rationalInvolution.baseChange ℝ
local notation "G" => AlgebraInvolution.Points D.rationalInvolution ℝ
local notation "R" => harrisSimilitude D C
local notation "e" => harrisSimilitudeRealLieEquiv D C
local notation "eC" => harrisSimilitudeComplexLieEquiv D C
local notation "𝔠₀" => D.archimedeanCentralizerLie C
local notation "𝔠" => D.complexArchimedeanCentralizerLie C
local notation "μ" => AlgebraInvolution.lieMultiplier τ D.injective_algebraMap_real
local notation "Z" => (τ).lieScalarSection (2 : ℝ)

private theorem mem_realK_iff (X : D.realLieAlgebra) :
    letI : Module.Finite ℚ A := D.finite_rat
    e X ∈ (R).realKAlgebra ↔ X ∈ 𝔠₀ ∧ μ X = 0 := by
  let : Module.Finite ℚ A := D.finite_rat
  let x : B := X
  let H := (D.realPositiveKottwitzHom C).val
  let h := D.kottwitzRealHom C
  have hIH : h Complex.I * h (-Complex.I) = 1 := H.hom_I_mul_hom_neg_I
  have hHI : h (-Complex.I) * h Complex.I = 1 := H.hom_neg_I_mul_hom_I
  have hskew (hμ : μ X = 0) : τ x = -x := by
    have hs := (τ).add_apply_eq_lieMultiplier D.injective_algebraMap_real X
    change x + τ x = algebraMap ℝ B (μ X) at hs
    rw [hμ, map_zero] at hs
    exact eq_neg_of_add_eq_zero_right hs
  rw [(R).mem_realKAlgebra]
  constructor
  · intro hY
    have hν := congrArg SimilitudeAmbient.snd hY
    change μ X = -(μ X) at hν
    have hμ : μ X = 0 := by linarith
    refine ⟨?_, hμ⟩
    have hh := congrArg SimilitudeAmbient.fst hY
    change h (-Complex.I) * τ x * h Complex.I = -x at hh
    rw [hskew hμ, mul_neg, neg_mul, neg_inj] at hh
    have hI : x * h Complex.I = h Complex.I * x := by
      calc
        x * h Complex.I = h Complex.I * (h (-Complex.I) * x * h Complex.I) := by
          rw [← mul_assoc, ← mul_assoc, hIH, one_mul]
        _ = h Complex.I * x := by rw [hh]
    let p : ℂ →ₗ[ℝ] B := (LinearMap.mulLeft ℝ x).comp h.toLinearMap
    let q : ℂ →ₗ[ℝ] B := (LinearMap.mulRight ℝ x).comp h.toLinearMap
    have hpq : p = q := by
      apply Complex.basisOneI.ext
      intro i
      fin_cases i
      · change x * h (Complex.basisOneI 0) = h (Complex.basisOneI 0) * x
        simp only [Complex.coe_basisOneI, Matrix.cons_val_zero, map_one, mul_one, one_mul]
      · change x * h (Complex.basisOneI 1) = h (Complex.basisOneI 1) * x
        simpa only [Complex.coe_basisOneI, Matrix.cons_val_one, Matrix.cons_val_zero] using hI
    exact fun z => LinearMap.congr_fun hpq z
  · rintro ⟨hX, hμ⟩
    apply SimilitudeAmbient.ext
    · change h (-Complex.I) * τ x * h Complex.I = -x
      change ∀ z, x * h z = h z * x at hX
      rw [hskew hμ, mul_neg, neg_mul, ← hX (-Complex.I), mul_assoc,
        hHI, mul_one]
    · change μ X = -(μ X)
      simp only [hμ, neg_zero]

private theorem exp_smul_scalar_mem_splitComponent (t : ℝ) :
    letI : Module.Finite ℚ A := D.finite_rat
    (R).exp (t • e Z) ∈ (R).splitComponent := by
  let : Module.Finite ℚ A := D.finite_rat
  have hZ : (Z : B) = 1 := by
    rw [AlgebraInvolution.coe_lieScalarSection,
      div_self (by norm_num : (2 : ℝ) ≠ 0), map_one]
  apply (R).exp_mem_splitComponent
  apply (R).lieSplitComponent.smul_mem t
  rw [(R).mem_lieSplitComponent_iff_commute]
  refine ⟨?_, fun Y => ?_⟩
  · apply SimilitudeAmbient.ext
    · change (D.realPositiveKottwitzHom C).val.twist (Z : B) = (Z : B)
      rw [hZ, AlgebraInvolution.apply_one]
    · rfl
  · show (e Z).val * Y.val = Y.val * (e Z).val
    apply SimilitudeAmbient.ext
    · change (Z : B) * SimilitudeAmbient.fst Y.val = SimilitudeAmbient.fst Y.val * (Z : B)
      rw [hZ, one_mul, mul_one]
    · exact mul_comm _ _

private theorem mem_centralizerLie_of_exp {X : D.realLieAlgebra}
    (hX : letI : Module.Finite ℚ A := D.finite_rat
      ∀ t : ℝ, (R).exp (t • e X) ∈ D.archimedeanCentralizer C) : X ∈ 𝔠₀ := by
  let : Module.Finite ℚ A := D.finite_rat
  let := moduleNormedRing S
  let := moduleNormedAlgebra S
  let : TopologicalSpace B := moduleTopology ℝ B
  have : IsModuleTopology ℝ B := ⟨rfl⟩
  let := moduleNormedRing B
  let := moduleNormedAlgebra B
  intro z
  let b := D.kottwitzRealHom C z
  let p : S →L[ℝ] B :=
    ((LinearMap.mulRight ℝ b - LinearMap.mulLeft ℝ b).comp
      SimilitudeAmbient.fst.toLinearMap).toContinuousLinearMap
  have hd := p.hasFDerivAt.comp_hasDerivAt 0 ((R).hasDerivAt_toUnits_exp_smul (e X))
  have hz : (fun t : ℝ => p ((R).toUnits ((R).exp (t • e X)) : S)) = fun _ => 0 := by
    funext t
    exact sub_eq_zero.mpr ((D.mem_archimedeanCentralizer_iff C _).mp (hX t) z)
  change HasDerivAt (fun t : ℝ => p ((R).toUnits ((R).exp (t • e X)) : S))
    (p (e X).val) 0 at hd
  rw [hz] at hd
  exact sub_eq_zero.mp (hd.unique (hasDerivAt_const _ _))

private theorem tmul_mem_complexCentralizer {X : D.realLieAlgebra}
    (hX : X ∈ 𝔠₀) (c : ℂ) : c ⊗ₜ[ℝ] X ∈ 𝔠 := by
  have h := (𝔠).smul_mem c (LieSubalgebra.subset_lieSpan
    (show (1 : ℂ) ⊗ₜ[ℝ] X ∈ Set.range (fun Y : 𝔠₀ =>
      (1 : ℂ) ⊗ₜ[ℝ] (Y : D.realLieAlgebra)) from ⟨⟨X, hX⟩, rfl⟩))
  simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using h

set_option maxHeartbeats 1500000 in
private theorem mem_complexCentralizer_iff (x : D.complexLieAlgebra) :
    letI : Module.Finite ℚ A := D.finite_rat
    x ∈ 𝔠 ↔ ∃ y ∈ (R).kAlgebra, ∃ (c : ℂ) (Y : (R).lieAlgebra),
      (∀ t : ℝ, (R).exp (t • Y) ∈ (R).splitComponent) ∧ eC x = y + c ⊗ₜ[ℝ] Y := by
  let : Module.Finite ℚ A := D.finite_rat
  constructor
  · intro hx
    let j₀ := LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) (𝔠₀).incl
    have hj₀ (s : ℂ ⊗[ℝ] 𝔠₀) : (𝔠₀).incl.toLinearMap.baseChange ℂ s = j₀ s := by
      induction s using TensorProduct.inductionOn with
      | tmul c X => rfl
      | add s t hs ht => rw [map_add, map_add, hs, ht]
    let j : ℂ ⊗[ℝ] 𝔠₀ →ₗ⁅ℂ⁆ D.complexLieAlgebra :=
      { (𝔠₀).incl.toLinearMap.baseChange ℂ with
        map_lie' := by
          intro s t
          change (𝔠₀).incl.toLinearMap.baseChange ℂ ⁅s, t⁆ =
            ⁅(𝔠₀).incl.toLinearMap.baseChange ℂ s, (𝔠₀).incl.toLinearMap.baseChange ℂ t⁆
          simpa only [hj₀] using j₀.map_lie s t }
    have hspan : 𝔠 ≤ j.range := LieSubalgebra.lieSpan_le.mpr
      (fun _ ⟨X, hx⟩ => ⟨(1 : ℂ) ⊗ₜ[ℝ] X, hx⟩)
    obtain ⟨x₀, rfl⟩ := hspan hx
    suffices ∃ y ∈ (R).kAlgebra, ∃ c : ℂ, eC (j x₀) = y + c ⊗ₜ[ℝ] e Z by
      obtain ⟨y, hy, c, hc⟩ := this
      exact ⟨y, hy, c, e Z, exp_smul_scalar_mem_splitComponent D C, hc⟩
    clear hx
    induction x₀ using TensorProduct.inductionOn with
    | tmul c X =>
      let a := μ (X : D.realLieAlgebra) / 2
      let X₀ := (τ).unitaryLieProjection D.injective_algebraMap_real (X : D.realLieAlgebra)
      have hμ₀ : μ (X₀ : D.realLieAlgebra) = 0 :=
        LieHom.mem_ker.mp X₀.property
      have hX₀ : e X₀ ∈ (R).realKAlgebra := (mem_realK_iff D C X₀).mpr
        ⟨fun z => ((τ).commute_unitaryLieProjection_iff D.injective_algebraMap_real
          (X : D.realLieAlgebra) (D.kottwitzRealHom C z)).mpr (X.property z), hμ₀⟩
      refine ⟨c ⊗ₜ[ℝ] e X₀, Submodule.tmul_mem_baseChange_of_mem c hX₀,
        (a : ℂ) * c, ?_⟩
      have he : (X : D.realLieAlgebra) = (X₀ : D.realLieAlgebra) + a • Z := by
        have ha : a • (2 : ℝ) = μ (X : D.realLieAlgebra) :=
          div_mul_cancel₀ _ (by norm_num)
        change (X : D.realLieAlgebra) =
          ((τ).unitaryLieProjection D.injective_algebraMap_real
            (X : D.realLieAlgebra) : D.realLieAlgebra) + a • Z
        rw [AlgebraInvolution.coe_unitaryLieProjection, ← map_smul, ha, sub_add_cancel]
      change eC (c ⊗ₜ[ℝ] (X : D.realLieAlgebra)) = _
      rw [harrisSimilitudeComplexLieEquiv_tmul, he, map_add, map_smul,
        TensorProduct.tmul_add, ← TensorProduct.smul_tmul, Complex.real_smul]
    | add x₁ x₂ hx₁ hx₂ =>
      obtain ⟨y₁, hy₁, c₁, h₁⟩ := hx₁
      obtain ⟨y₂, hy₂, c₂, h₂⟩ := hx₂
      exact ⟨y₁ + y₂, (R).kAlgebra.add_mem hy₁ hy₂, c₁ + c₂, by
        rw [map_add, map_add, h₁, h₂, TensorProduct.add_tmul, add_add_add_comm]⟩
  · rintro ⟨y, hy, c, Y, hY, he⟩
    have hy' : (eC).symm y ∈ 𝔠 := by
      have hle : (R).kAlgebra.toSubmodule ≤ (𝔠).toSubmodule.comap
          (eC).symm.toLinearEquiv.toLinearMap := by
        rw [(R).kAlgebra_toSubmodule_eq_span, Submodule.span_le]
        rintro _ ⟨W, hW, rfl⟩
        obtain ⟨X, rfl⟩ := (e).surjective W
        change (eC).symm ((1 : ℂ) ⊗ₜ[ℝ] e X) ∈ 𝔠
        rw [← harrisSimilitudeComplexLieEquiv_tmul, LieEquiv.symm_apply_apply]
        exact tmul_mem_complexCentralizer D C ((mem_realK_iff D C X).mp hW).1 1
      exact hle hy
    obtain ⟨X, rfl⟩ := (e).surjective Y
    have hX : X ∈ 𝔠₀ := mem_centralizerLie_of_exp D C fun t =>
      mem_archimedeanCentralizer_of_mem_center D C _
        (harrisSimilitude_splitComponent_le_center D C (hY t))
    have hx : x = (eC).symm y + c ⊗ₜ[ℝ] X := (eC).injective (by
      rw [map_add]
      change eC x = eC ((eC).symm y) + eC (c ⊗ₜ[ℝ] X)
      rw [LieEquiv.apply_symm_apply, harrisSimilitudeComplexLieEquiv_tmul]
      exact he)
    rw [hx]
    exact (𝔠).add_mem hy' (tmul_mem_complexCentralizer D C hX c)

set_option maxHeartbeats 1000000 in
/-- The two pairs have corresponding real forms, complex compact Lie algebras up
to the split direction, adjoint actions, and tangent curves. -/
theorem harrisSimilitudeLieBridge : HarrisSimilitudeLieBridge D C := by
  let : Module.Finite ℚ A := D.finite_rat
  refine ⟨?_, mem_complexCentralizer_iff D C, ?_, ?_⟩
  · intro x
    change x ∈ Set.range (fun X : D.realLieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] X) ↔
      eC x ∈ Set.range (fun Y : (R).lieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] Y)
    constructor
    · rintro ⟨X, rfl⟩
      exact ⟨e X, rfl⟩
    · rintro ⟨Y, hY⟩
      obtain ⟨X, rfl⟩ := (e).surjective Y
      exact ⟨X, (eC).injective hY⟩
  · intro k hK hKinf x
    exact harrisSimilitudeComplexLieEquiv_complexAdjoint D C k x
  · intro γ hK hKinf x
    change D.archimedeanTangent C (fun t => ⟨γ t, hKinf t⟩) x ↔
      (R).IsPairTangent (fun t => ⟨γ t, hK t⟩) (eC x)
    constructor
    · rintro ⟨h₀, X, rfl, hX⟩
      have hγ : γ 0 = 1 := congrArg Subtype.val h₀
      exact ⟨Subtype.ext hγ, e X, rfl, harrisSimilitude_hasDerivAt_toUnits D C hγ X hX⟩
    · rintro ⟨h₀, Y, hY, hγ⟩
      obtain ⟨X, rfl⟩ := (e).surjective Y
      have hγ₀ : γ 0 = 1 := congrArg (fun k : (R).maximalCompact => k.val) h₀
      refine ⟨Subtype.ext hγ₀, X, (eC).injective hY, ?_⟩
      intro ℓ
      let := moduleNormedRing S
      let := moduleNormedAlgebra S
      let p : S →L[ℝ] ℝ := (ℓ.comp SimilitudeAmbient.fst.toLinearMap).toContinuousLinearMap
      exact p.hasFDerivAt.comp_hasDerivAt 0 hγ

end Langlands.RealReductive.Bridge
