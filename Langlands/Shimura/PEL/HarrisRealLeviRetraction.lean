import Langlands.Shimura.PEL.HarrisRealLeviProjection

/-! # A Levi retraction of the Harris real line stabilizer -/

noncomputable section

open NumberField Matrix
open Langlands.Algebra.RankOneMatrix
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

variable {r : ℕ}

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "hab" => harrisWitt_indices_ne r
local notation "hr" => Nat.succ_pos r
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "B" => ℝ ⊗[ℚ] A
local notation "Places" => E →+* ℝ
local notation "place" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "τ" => AlgebraInvolution.baseChange σ ℝ
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "H" => HarrisRealGroup (r + 2) Places place
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "Pₘ" => harrisIsotropicLineStabilizer (I := Places) (d := place) hr
local notation "e" => D.realMatrixEquiv C
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "W" => harrisRealWittEvaluation D C
local notation "R" => harrisRealLeviProjection D C
local notation "π" => harrisRealParabolicProjection D C

private local instance : TopologicalSpace B := moduleTopology ℝ B
private local instance : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup ℝ B

attribute [local instance 100] LieRing.ofAssociativeRing

private def modelPoint (p : P) : Pₘ := ⟨chart (p : G), p.property⟩

private theorem parabolic_triangular (p : P) :
    (W ((p : G).val.1 : B)).BlockTriangular (fun i => -weight a b i) := by
  change (harrisWittParabolicMatrix (modelPoint D C p)).BlockTriangular _
  obtain ⟨hc, hrw⟩ := harrisWittParabolicMatrix_preserves_flag (modelPoint D C p)
  intro i j h
  change -weight a b j < -weight a b i at h
  have hij : weight a b i < weight a b j := by omega
  by_cases hj : j = a
  · subst j
    have hi : i ≠ a := by
      intro hi
      rw [hi] at hij
      exact (lt_irrefl _) hij
    exact hc i hi
  by_cases hi : i = b
  · subst i
    have hj' : j ≠ b := by
      intro hj'
      rw [hj'] at hij
      exact (lt_irrefl _) hij
    exact hrw j hj'
  have hlo := @zero_le_weight (Fin (r + 2)) _ a b i hi
  have hhi := @weight_le_zero (Fin (r + 2)) _ a b j hj
  omega

private theorem unit_mul_inverse (p : P) :
    R ((p : G).val.1 : B) * R (((p⁻¹ : P) : G).val.1 : B) = 1 := by
  rw [← harrisRealLeviProjection_mul D C _ _
    (parabolic_triangular D C p) (parabolic_triangular D C p⁻¹)]
  change R ((↑(p : G).val.1 : B) * (↑((p : G).val.1⁻¹ : Bˣ) : B)) = 1
  rw [Units.mul_inv, harrisRealLeviProjection_one]

private def leviUnit (p : P) : Bˣ :=
  ⟨R ((p : G).val.1 : B), R (((p⁻¹ : P) : G).val.1 : B),
    unit_mul_inverse D C p, by simpa only [inv_inv] using unit_mul_inverse D C p⁻¹⟩

private def leviPoint (p : P) : G :=
  ⟨(leviUnit D C p, (p : G).val.2), ((τ).mem_similitudes_iff _).mpr (by
    change R ((p : G).val.1 : B) * τ (R ((p : G).val.1 : B)) =
      algebraMap ℝ B ((p : G).val.2 : ℝ)
    rw [harrisRealLeviProjection_involution, AlgebraInvolution.apply_of_mem_similitudes (p : G),
      map_smul, mul_smul_comm]
    change ((p : G).val.2 : ℝ) •
      (R ((p : G).val.1 : B) * R (((p⁻¹ : P) : G).val.1 : B)) = _
    rw [unit_mul_inverse, Algebra.algebraMap_eq_smul_one])⟩

private theorem wittConjugation_mulVec (T : Mat) (v : Fin (r + 2) → ℂ) :
    wittConjugation hab T *ᵥ wittBasis hab v = wittBasis hab (T *ᵥ v) := by
  change Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm
    ((wittBasis hab).conjAlgEquiv ℂ (Matrix.toLinAlgEquiv' T))) (wittBasis hab v) = _
  simp only [AlgEquiv.apply_symm_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Matrix.toLinAlgEquiv'_apply]

private theorem wittBasis_line :
    wittBasis hab (Pi.single a (1 : ℂ)) = harrisIsotropicColumn hr := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [wittBasis, Ne.symm hab]
  · have hb : (j.castSucc : Fin (r + 2)) ≠ b := Fin.castSucc_ne_last j
    by_cases hj : j = 0
    · subst j
      simp [wittBasis, harrisIsotropicColumn]
    · have ha : (j.castSucc : Fin (r + 2)) ≠ a :=
        fun h => hj (Fin.ext (congrArg (fun i : Fin (r + 2) => i.val) h))
      simp [wittBasis, harrisIsotropicColumn, ha, hb, hj]

private theorem leviPoint_line (p : P) : leviPoint D C p ∈ P := by
  let p' := modelPoint D C p
  let U := leviMatrixProjection a b (harrisWittParabolicMatrix p')
  change chart (leviPoint D C p) ∈ harrisIsotropicLineStabilizer hr
  apply (mem_harrisIsotropicLineStabilizer_iff hr _).mpr
  refine ⟨harrisIsotropicLineCharacter hr p', ?_⟩
  have he : (harrisMatrixAt place (chart (leviPoint D C p)) : Mat) = wittConjugation hab U := by
    apply (wittConjugation hab).symm.injective
    change W (R ((p : G).val.1 : B)) = (wittConjugation hab).symm (wittConjugation hab U)
    rw [AlgEquiv.symm_apply_apply]
    exact harrisRealLeviProjection_witt D C _
  have hU : U *ᵥ Pi.single a 1 = (harrisIsotropicLineCharacter hr p' : ℂ) • Pi.single a 1 := by
    rw [Matrix.mulVec_single_one]
    funext i
    by_cases hi : i = a
    · subst i
      simp [U, leviMatrixProjection_apply, Matrix.col_apply, harrisWittParabolicMatrix_firstDiagonal]
    · have hz := (harrisWittParabolicMatrix_preserves_flag p').1 i hi
      simp [U, leviMatrixProjection_apply, Matrix.col_apply, hz, Pi.single_eq_of_ne hi]
  rw [he, ← wittBasis_line, wittConjugation_mulVec, hU, map_smul]

/-- Retract the real line stabilizer onto its Witt block-diagonal subgroup. -/
def harrisRealLeviRetraction : P →* P where
  toFun p := ⟨leviPoint D C p, leviPoint_line D C p⟩
  map_one' := by
    apply Subtype.ext
    apply (τ).underlyingUnit_injective D.injective_algebraMap_real
    apply Units.ext
    exact harrisRealLeviProjection_one D C
  map_mul' p q := by
    apply Subtype.ext
    apply (τ).underlyingUnit_injective D.injective_algebraMap_real
    apply Units.ext
    exact harrisRealLeviProjection_mul D C _ _ (parabolic_triangular D C p)
      (parabolic_triangular D C q)

local notation "l" => harrisRealLeviRetraction D C

theorem harrisRealLeviRetraction_value (p : P) :
    (((l p : P) : G).val.1 : B) = R ((p : G).val.1 : B) := rfl

theorem continuous_harrisRealLeviRetraction : Continuous (harrisRealLeviRetraction D C) := by
  have hval : Continuous fun p : P => (p : G).val.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hν : Continuous fun p : P => (p : G).val.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have h := continuous_harrisRealLeviProjection D C
  have hU : Continuous (leviUnit D C) :=
    Units.continuous_iff.mpr
      ⟨h.comp (Units.continuous_val.comp hval), h.comp (Units.continuous_coe_inv.comp hval)⟩
  exact ((hU.prodMk hν).subtype_mk _).subtype_mk _

private theorem retraction_witt (p : P) :
    harrisWittParabolicMatrix (modelPoint D C (l p)) =
      leviMatrixProjection a b (harrisWittParabolicMatrix (modelPoint D C p)) :=
  harrisRealLeviProjection_witt D C _

theorem harrisRealParabolicProjection_levi (p : P) : π (l p) = π p := by
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_))
  · apply Units.ext
    change (harrisIsotropicLineCharacter hr (modelPoint D C (l p)) : ℂ) =
      (harrisIsotropicLineCharacter hr (modelPoint D C p) : ℂ)
    rw [← harrisWittParabolicMatrix_firstDiagonal, ← harrisWittParabolicMatrix_firstDiagonal,
      retraction_witt, leviMatrixProjection_apply, ite_eq_left rfl]
  · apply Units.ext
    change (harrisParabolicMiddleBlock (modelPoint D C (l p)) : Matrix (Middle a b) (Middle a b) ℂ) =
      (harrisParabolicMiddleBlock (modelPoint D C p) : Matrix (Middle a b) (Middle a b) ℂ)
    rw [harrisParabolicMiddleBlock_val, harrisParabolicMiddleBlock_val, retraction_witt]
    ext i j
    have hi : weight a b (i : Fin (r + 2)) = 0 := by simp [weight, i.property.1, i.property.2]
    have hj : weight a b (j : Fin (r + 2)) = 0 := by simp [weight, j.property.1, j.property.2]
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, leviMatrixProjection_apply,
      hi, hj, ite_eq_left rfl]
  · funext i
    apply Units.ext
    exact harrisRealLeviProjection_other D C ((p : G).val.1 : B) i.val i.property

private theorem retraction_eq_one_of_projection (p : P) (hp : π p = 1) : l p = 1 := by
  let p' := modelPoint D C p
  have hl : harrisIsotropicLineCharacter hr p' = 1 := congrArg (fun q => q.1) hp
  have hν : (p : G).val.2 = 1 := congrArg (fun q => q.2.1) hp
  have hm : harrisParabolicMiddleBlock p' = 1 := congrArg (fun q => q.2.2.1) hp
  have hν' : (p' : H).val.2 = 1 :=
    (C.realSimilitudesEquiv_multiplier D.totallyRealBasis (p : G)).trans hν
  have hpos := mem_positive.mp (harrisWittParabolicKernelStatement p' hl hν' hm)
  apply Subtype.ext
  apply (τ).underlyingUnit_injective D.injective_algebraMap_real
  apply Units.ext
  change R ((p : G).val.1 : B) = 1
  apply (e).injective
  funext i
  by_cases hi : i = place
  · subst i
    apply (wittConjugation hab).symm.injective
    change W (R ((p : G).val.1 : B)) = W 1
    rw [harrisRealLeviProjection_witt, map_one]
    change leviMatrixProjection a b (harrisWittParabolicMatrix p') = 1
    ext j k
    by_cases hjk : weight a b j = weight a b k
    · have h := hpos j k hjk.le
      simpa only [Matrix.sub_apply, sub_eq_zero, leviMatrixProjection_apply, hjk, ite_true] using h
    · have hn : j ≠ k := fun he => hjk (congrArg (weight a b) he)
      rw [leviMatrixProjection_apply, ite_eq_right hjk, Matrix.one_apply_ne hn]
  · have h : harrisMatrixAt i (p' : H) = 1 := congrArg (fun q => q.2.2.2 ⟨i, hi⟩) hp
    rw [harrisRealLeviProjection_other D C _ i hi, map_one]
    exact congrArg (fun U : Matˣ => (U : Mat)) h

theorem harrisRealLeviRetraction_eq_iff (p q : P) : l p = l q ↔ π p = π q := by
  constructor
  · intro h
    simpa only [harrisRealParabolicProjection_levi] using congrArg (π : P → _) h
  · intro h
    have hk : π (p * q⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    have hlk := retraction_eq_one_of_projection D C (p * q⁻¹) hk
    rw [map_mul, map_inv] at hlk
    exact mul_inv_eq_one.mp hlk

/-- The Levi retraction preserves the diagonal data and has exactly the fibres of
the parabolic projection. -/
def HarrisRealLeviRetractionStatement : Prop :=
  (∀ p : P, π (l p) = π p) ∧ ∀ p q : P, l p = l q ↔ π p = π q

theorem harrisRealLeviRetractionStatement : HarrisRealLeviRetractionStatement D C :=
  ⟨harrisRealParabolicProjection_levi D C, harrisRealLeviRetraction_eq_iff D C⟩

end Langlands.Shimura.KottwitzReal
