import Langlands.Shimura.PEL.HarrisTaylorCMClozelRationalCoefficientStatement
import Langlands.Shimura.PEL.HarrisTaylorCMAlgebraicDifferential
import Langlands.Shimura.PEL.HarrisTaylorCMCentralWeightsProof
import Langlands.Shimura.Coefficients.SplitHighestWeightAction
import Langlands.Shimura.Unitary.CMNumberFieldSplitChart

/-! # Rational coefficient systems extending Clozel's coefficient system -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct BigOperators Matrix
open Matrix (GeneralLinearGroup)
open Langlands.Global.ArchimedeanGL (EmbeddingIndex)
open Langlands.Representation.GLHighestWeight

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

local notation "I" => E →+* ℝ
local notation "n" => r + 1
local notation "Mat" S => Matrix (Fin n) (Fin n) S

section Split

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  (χ : K ⊗[ℚ] A ≃ₐ[K] (((E →+* ℝ) × Bool) → Matrix (Fin (r + 1)) (Fin (r + 1)) K))
  (e : (E →+* ℝ) → Fin (r + 1) → ℕ) (c : (E →+* ℝ) → ℤ)

local notation "G" => D.rationalInvolution
local notation "V" => ℂ ⊗[K] (Fin (hwDim e) → K)
local notation "Γ" => harrisArchimedeanInvolution n I C.distinguished

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
private theorem splitHighestWeightHarrisScalar (t : ℝˣ) :
    cmHarrisRealCoefficientRep D C
      (splitHighestWeightAction χ (D.rationalInvolution.baseChange K) e c) ((Γ).scalarSimilitude t) =
      ((t : ℝ) : ℂ) ^ hwTwistDegree e c • LinearMap.id := by
  let σ := D.rationalInvolution.baseChange K
  let ρ := splitHighestWeightAction χ σ e c
  let g := (Γ).scalarSimilitude t
  let b := D.totallyRealBasis
  let q := (C.realSimilitudesEquiv b).symm g
  let u := Units.map Complex.ofRealHom.toMonoidHom t
  have hq : (q.val.1 : ℝ ⊗[ℚ] A) = algebraMap ℝ (ℝ ⊗[ℚ] A) (t : ℝ) := by
    apply (C.realMatrixEquiv b).injective
    rw [AlgEquiv.commutes]
    exact congrArg (fun z : (Γ).similitudes => z.val.1.val) ((C.realSimilitudesEquiv b).apply_symm_apply g)
  let p := cmHarrisRealCoefficientMap (K := K) D C g
  have hp : (p.val.1 : ℂ ⊗[K] (K ⊗[ℚ] A)) =
      algebraMap ℂ (ℂ ⊗[K] (K ⊗[ℚ] A)) (u : ℂ) := by
    change (baseChangeTowerEquiv ℚ K ℂ A)
      (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) (q.val.1 : ℝ ⊗[ℚ] A)) = _
    rw [hq, changeCoefficients_scalar, AlgEquiv.commutes]
    rfl
  have hscalar (m : ℕ) (s : ℂˣ) :
      (Matrix.GeneralLinearGroup.scalar (Fin m) s).val =
        (s : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hpoint : splitPointMatrices χ ℂ σ p =
      fun _ => Matrix.GeneralLinearGroup.scalar (Fin n) u := by
    funext i
    apply Units.ext
    rw [splitPointMatrices_val, hp, AlgEquiv.commutes, hscalar]
    ext k l
    simp only [Pi.algebraMap_apply, Matrix.algebraMap_matrix_apply, Matrix.smul_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  apply LinearMap.ext
  intro x
  change (ρ).act ℂ p x = ((u : ℂ) ^ hwTwistDegree e c) • x
  apply (splitWeightCoordinates e ℂ).injective
  rw [splitHighestWeightAction_apply, hpoint, hwTwist_scalar, hscalar, Matrix.smul_mulVec,
    Matrix.one_mulVec, LinearEquiv.map_smul, Units.val_zpow_eq_zpow_val]

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
private theorem splitHighestWeightHarrisIntertwining
    (P : I → GeneralLinearGroup (Fin n) ℂ)
    (hP : ∀ (x : ℂ ⊗[ℚ] A) (i : I),
      (C.scalarMatrixEquiv D.totallyRealBasis ℂ x i).1 =
        (P i).val * splitMatrixEquiv χ ℂ (baseChangeTowerEquiv ℚ K ℂ A x) (i, true) * (P i)⁻¹.val) :
    ∃ B : V ≃ₗ[ℂ] (Fin (hwDim e) → ℂ), ∀ (X : HarrisUnitaryLieAlgebra n I) (y : V),
      B (((cmHarrisAlgebraicDifferential D C
          (splitHighestWeightAction χ (D.rationalInvolution.baseChange K) e c)).comp
        (harrisUnitaryLieInclusion n I)) X y) =
        hwTwistLie e c X.matrices *ᵥ B y := by
  let ρ := splitHighestWeightAction χ (D.rationalInvolution.baseChange K) e c
  let a := hwTwist e c P
  let B : V ≃ₗ[ℂ] (Fin (hwDim e) → ℂ) :=
    (splitWeightCoordinates e ℂ).trans (GeneralLinearGroup.toLin a).toLinearEquiv
  refine ⟨B, ?_⟩
  intro X y
  have hA : Function.Injective (algebraMap ℂ (ℂ ⊗[ℚ] A)) := by
    have : IsSimpleRing A := D.simple
    exact Algebra.TensorProduct.includeLeft_injective (S := ℂ) (algebraMap ℚ A).injective
  let H := C.harrisComplexLieEquiv D.totallyRealBasis hA
  let z := H.symm (harrisUnitaryLieInclusion n I X)
  let Z := fun i => splitMatrixEquiv χ ℂ (baseChangeTowerEquiv ℚ K ℂ A z.val) (i, true)
  have hZ : X.matrices = fun i => (P i).val * Z i * (P i)⁻¹.val := by
    funext i
    have hz := congrArg (fun Y : HarrisLieAlgebra n I => Y.matrices i)
      (H.apply_symm_apply (harrisUnitaryLieInclusion n I X))
    exact hz.symm.trans (hP z.val i)
  change a.val *ᵥ splitWeightCoordinates e ℂ
    ((ρ).differential ℂ (D.injective_algebraMap_complex K) (towerLie G K ℂ z) y) = _
  rw [splitHighestWeightAction_differential]
  have ht : (towerLie G K ℂ z).val = baseChangeTowerEquiv ℚ K ℂ A z.val := by
    exact (DFunLike.congr_fun (baseChangeTowerEquiv_toAlgHom_eq_towerMap (A := A) K ℂ) z.val).symm
  rw [ht]
  change a.val *ᵥ (hwTwistLie e c Z *ᵥ splitWeightCoordinates e ℂ y) =
    hwTwistLie e c X.matrices *ᵥ (a.val *ᵥ splitWeightCoordinates e ℂ y)
  rw [hZ, hwTwistLie_conjugation, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc
    (a.val * hwTwistLie e c Z), Units.inv_mul, mul_one]

omit [IsTotallyReal E] [NumberField K] in
private theorem splitHighestWeightHarrisLie
    (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
    (B : V ≃ₗ[ℂ] (Fin (hwDim e) → ℂ))
    (hB : ∀ X y, B (ξ X y) = hwTwistLie e c X.matrices *ᵥ B y)
    (κ : I → Fin n → ℤ)
    (hweight : ∀ i k, (hwWeight e i k : ℤ) + c i = κ i k) :
    Archimedean.IsIrreducibleLieRepresentation ξ ∧ IsHarrisUnitaryHighestWeight ξ κ := by
  let _ : Nonempty (Fin (hwDim e)) := ⟨⟨0, hwDim_pos e⟩⟩
  constructor
  · refine ⟨B.symm.injective.nontrivial, ?_⟩
    intro N hN
    let M := N.map B.toLinearMap
    have hM (Z : I → Mat ℂ) (w : Fin (hwDim e) → ℂ) (hw : w ∈ M) :
        hwTwistLie e c Z *ᵥ w ∈ M := by
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hw
      exact Submodule.mem_map.mpr ⟨ξ (HarrisUnitaryLieAlgebra.mk Z) y, hN _ y hy,
        hB (HarrisUnitaryLieAlgebra.mk Z) y⟩
    rcases hwTwistLie_irreducible e c M hM with h | h
    · exact Or.inl ((Submodule.map_eq_bot_iff (e := B)).mp h)
    · exact Or.inr ((Submodule.map_eq_top_iff (e := B)).mp h)
  · let v : Fin (hwDim e) → ℂ := fun j => algebraMap ℚ ℂ (hwVector e j)
    let w := B.symm v
    have hw : B w = v := B.apply_symm_apply v
    have action (X : HarrisUnitaryLieAlgebra n I) (hX : ∀ i, (X.matrices i).BlockTriangular id) :
        B (ξ X w) = (∑ i, ∑ k, (κ i k : ℂ) * X.matrices i k k) • v := by
      rw [hB, hw]
      simpa only [v, hweight] using hwTwistLie_mulVec_hwVector e c X.matrices hX
    refine ⟨w, ?_, ?_, ?_⟩
    · intro hz
      apply hwVector_map_ne_zero e (L := ℂ)
      change v = 0
      rw [← hw, hz, LinearEquiv.map_zero]
    · intro X hX
      apply B.injective
      rw [action X (fun i _ _ h => hX i _ _ h.le), LinearEquiv.map_zero]
      simp [fun i k => hX i k k le_rfl]
    · intro X hX
      apply B.injective
      rw [action X (fun i _ _ h => hX i _ _ h.ne'), LinearEquiv.map_smul, hw]

end Split

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
set_option maxHeartbeats 600000 in
/-- The determinant-twisted split highest weight representation gives a rational extension
of Clozel's coefficient system for the Harris charts. -/
theorem clozelRationalCoefficient : ClozelRationalCoefficientStatement D C := by
  let _ : IsCMField F := IsCMField.ofCMExtension E F
  let _ : IsScalarTower ℚ F A :=
    IsScalarTower.of_algebraMap_eq fun x => ((algebraMap F A).map_rat_algebraMap x).symm
  let _ : Module.Finite F A := D.finite
  let _ : Module.Finite ℚ A := Module.Finite.trans F A
  let Φ := harrisCMSection E (algebraMap L F) τ₀
  have hΦ : IsCMSection E F Φ := isCMSection_harrisCMSection E (algebraMap L F) τ₀
  intro wt hwt
  obtain ⟨K₀, hK₀, χ₀, hpair, hcentral⟩ := cmNumberFieldSplitChart D Φ hΦ
  let _ : NumberField K₀ := hK₀
  refine ⟨K₀, inferInstance, hK₀, algebraMap K₀ ℂ, ?_⟩
  intro K _ _ j ι hji
  let _ : Algebra K₀ K := ι.toAlgebra
  let _ : Algebra K ℂ := j.toAlgebra
  let _ : IsScalarTower ℚ K₀ K :=
    IsScalarTower.of_algebraMap_eq fun x => (ι.map_rat_algebraMap x).symm
  let _ : IsScalarTower ℚ K ℂ :=
    IsScalarTower.of_algebraMap_eq fun x => (j.map_rat_algebraMap x).symm
  let σ := D.rationalInvolution.baseChange K
  let chart : SplitChart D.rationalInvolution K (I × Bool) n := χ₀.extend
  let χ := chart.equiv
  have hχ (a : K ⊗[ℚ] A) (p : I × Bool) (k l : Fin n) :
      χ (σ a) p k l = χ a (p.1, !p.2) l.rev k.rev := by
    have h := chart.involution_eq a p k l
    have hp : chart.conj p = (p.1, !p.2) := hpair p
    rw [hp] at h
    exact h
  let κ := clozelCoefficientWeight Φ wt
  let e := weightExponents κ
  let c := weightShift κ
  have hκ (i : I) : StrictAnti (κ i) := clozelCoefficientWeight_strictAnti Φ hwt i
  have hweight (i : I) (k : Fin n) : (hwWeight e i k : ℤ) + c i = κ i k :=
    hwWeight_weightExponents κ (fun j => (hκ j).antitone) i k
  let W := Fin (hwDim e) → K
  let ρ : σ.AlgebraicRepresentation W := splitHighestWeightAction χ σ e c
  refine ⟨W, inferInstance, inferInstance, inferInstance, ρ, ?_, ?_, ?_, ?_⟩
  · exact splitHighestWeightAction_irreducible χ σ e c hχ
  · exact splitHighestWeightAction_regular χ σ e c hχ κ hκ hweight
  · exact ⟨hwTwistDegree e c, splitHighestWeightHarrisScalar D C χ e c⟩
  · let χℂ := (baseChangeTowerEquiv ℚ K ℂ A).trans (splitMatrixEquiv χ ℂ)
    have hcenter (p : I × Bool) (z : F) :
        χℂ (1 ⊗ₜ[ℚ] algebraMap F A z) p = Matrix.scalar (Fin n) (cmFactorEmbedding Φ p z) := by
      change splitMatrixEquiv χ ℂ (baseChangeTowerEquiv ℚ K ℂ A
        (1 ⊗ₜ[ℚ] algebraMap F A z)) p = _
      rw [baseChangeTowerEquiv_tmul, splitMatrixEquiv_tmul, one_smul, ← hcentral p z]
      change (χ₀.extendEquiv (1 ⊗ₜ[ℚ] algebraMap F A z) p).map (algebraMap K ℂ) = _
      rw [SplitChart.extendEquiv_tmul, one_smul]
      ext k l
      exact DFunLike.congr_fun hji (χ₀.equiv (1 ⊗ₜ[ℚ] algebraMap F A z) p k l)
    choose P hP using fun i =>
      exists_cmChart_conjugation D Φ hΦ C D.totallyRealBasis χℂ hcenter i
    have hP' (x : ℂ ⊗[ℚ] A) (i : I) :
        (C.scalarMatrixEquiv D.totallyRealBasis ℂ x i).1 =
          (P i).val * splitMatrixEquiv χ ℂ (baseChangeTowerEquiv ℚ K ℂ A x) (i, true) *
            (P i)⁻¹.val := hP i x
    obtain ⟨B, hB⟩ := splitHighestWeightHarrisIntertwining D C χ e c P hP'
    let ξ := (cmHarrisAlgebraicDifferential D C ρ).comp (harrisUnitaryLieInclusion n I)
    have ⟨hirr, hhw⟩ := splitHighestWeightHarrisLie e c ξ B hB κ hweight
    obtain ⟨dρ, hdρ, -⟩ := cmHarrisCoefficientCentralWeights D C ρ
    have hd : IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ)
        (cmHarrisAlgebraicDifferential D C ρ) :=
      eq_cmHarrisAlgebraicDifferential D C ρ dρ hdρ ▸ hdρ
    exact ⟨ξ, inferInstance, hirr, hhw, hd.unitary⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
