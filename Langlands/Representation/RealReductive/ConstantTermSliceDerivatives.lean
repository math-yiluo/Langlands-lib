import Langlands.Representation.RealReductive.CartanLeviQuotientMeasure
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Langlands.Representation.RealReductive.CartanWeylSubgroup
import Langlands.Representation.RealReductive.ConstantTermSliceCalculus
import Langlands.Representation.RealReductive.NilradicalConjugationHaar

/-! # Invariant and split derivatives of the normalized constant term

The exponential parameters of the Levi slice give smooth plots for the ambient
nilradical integral. Conjugation on the nilradical transfers the derivatives of
these plots to invariant derivatives of the original Schwartz function. -/

noncomputable section

open Filter MeasureTheory Langlands.LinearLieGroup Langlands.Geometry.Manifold
open scoped ContDiff ENNReal Manifold

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

open RealReductiveGroup

open private zeroExpStructure zeroRangeEquiv contMDiff_comp_zeroRangeEquiv_symm
  rightInvariantOperator coe_rightInvariantOperator
  from Langlands.Representation.RealReductive.Schwartz
open private mem_zeroGroupLieAlgebra_iff from
  Langlands.Representation.RealReductive.CartanWeylSubgroup

variable (P : ParabolicPair R)

private theorem toUnits_zeroGroupExp (X : R.zeroGroupLieAlgebra) :
    R.toUnits (R.zeroGroupExp X : G) = expUnit 𝔸 (X : 𝔸) :=
  congrArg Subtype.val (zeroRangeEquiv_zeroGroupExp R X)

/-- The inclusion of the Lie algebra of the Levi zero group. -/
def leviZeroLieInclusion : P.leviGroup.zeroGroupLieAlgebra →ₗ[ℝ] R.zeroGroupLieAlgebra :=
  Submodule.inclusion fun X hX => (mem_zeroGroupLieAlgebra_iff R).mpr fun t => by
    obtain ⟨m, hm⟩ := (mem_zeroGroupLieAlgebra_iff P.leviGroup).mp hX t
    exact ⟨P.leviZeroInclusion m, hm⟩

/-- The split directions of the Levi slice inside the Lie algebra of the zero group. -/
def splitZeroLieInclusion : P.splitZeroPart →ₗ[ℝ] R.zeroGroupLieAlgebra :=
  (P.splitPart.subtype.comp P.splitZeroPart.subtype).codRestrict R.zeroGroupLieAlgebra fun Y =>
    (mem_zeroGroupLieAlgebra_iff R).mpr fun t => by
      let X : R.lieAlgebra := ⟨(Y : P.splitPart), P.splitPart_le (Y : P.splitPart).2⟩
      exact ⟨⟨R.exp (t • X), P.mem_splitZeroPart.mp Y.2 t⟩, R.toUnits_exp _⟩

@[simp] theorem leviZeroInclusion_zeroGroupExp (X : P.leviGroup.zeroGroupLieAlgebra) :
    P.leviZeroInclusion (P.leviGroup.zeroGroupExp X) = R.zeroGroupExp (P.leviZeroLieInclusion X) := by
  apply Subtype.ext
  apply R.toUnits_injective
  show P.leviGroup.toUnits (P.leviGroup.zeroGroupExp X : P.leviSubgroup) =
    R.toUnits (R.zeroGroupExp (P.leviZeroLieInclusion X) : G)
  rw [toUnits_zeroGroupExp, toUnits_zeroGroupExp]
  rfl

@[simp] theorem zeroGroupExp_splitZeroLieInclusion (Y : P.splitZeroPart) :
    R.zeroGroupExp (P.splitZeroLieInclusion Y) = (P.splitZeroExp Y : R.zeroGroup) := by
  apply Subtype.ext
  apply R.toUnits_injective
  rw [toUnits_zeroGroupExp, P.coe_splitZeroExp, R.toUnits_exp]
  rfl

private theorem commute_leviZeroInclusion_splitZeroExp
    (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart) :
    Commute (P.leviZeroInclusion m) (P.splitZeroExp Y : R.zeroGroup) :=
  Subtype.ext (congrArg (fun z : P.leviSubgroup => (z : G))
    (P.commute_splitPartExp (m : P.leviSubgroup) (Y : P.splitPart)).eq)

private theorem splitZeroExp_add (Y Z : P.splitZeroPart) :
    (P.splitZeroExp (Y + Z) : R.zeroGroup) =
      (P.splitZeroExp Y : R.zeroGroup) * (P.splitZeroExp Z : R.zeroGroup) :=
  Subtype.ext (congrArg (fun z : P.leviSubgroup => (z : G))
    (P.splitPartExp_add (Y : P.splitPart) (Z : P.splitPart)))

private theorem commute_splitZeroExp (Y Z : P.splitZeroPart) :
    Commute (P.splitZeroExp Y : R.zeroGroup) (P.splitZeroExp Z : R.zeroGroup) := by
  show (P.splitZeroExp Y : R.zeroGroup) * (P.splitZeroExp Z : R.zeroGroup) = _
  rw [← P.splitZeroExp_add, add_comm, P.splitZeroExp_add]

/-- The coordinates `m exp Y` on the Levi slice, considered in the ambient zero group. -/
def leviSlicePoint (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart) : R.zeroGroup :=
  P.leviZeroInclusion m * (P.splitZeroExp Y : R.zeroGroup)

private theorem leviSlicePoint_mul_exp (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart)
    (X : P.leviGroup.zeroGroupLieAlgebra) :
    P.leviSlicePoint (m * P.leviGroup.zeroGroupExp X) Y =
      P.leviSlicePoint m Y * R.zeroGroupExp (P.leviZeroLieInclusion X) := by
  simp only [leviSlicePoint, map_mul, mul_assoc]
  rw [(P.commute_leviZeroInclusion_splitZeroExp (P.leviGroup.zeroGroupExp X) Y).eq,
    leviZeroInclusion_zeroGroupExp]

private theorem leviSlicePoint_exp_mul (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart)
    (X : P.leviGroup.zeroGroupLieAlgebra) :
    P.leviSlicePoint (P.leviGroup.zeroGroupExp X * m) Y =
      R.zeroGroupExp (P.leviZeroLieInclusion X) * P.leviSlicePoint m Y := by
  simp only [leviSlicePoint, map_mul, leviZeroInclusion_zeroGroupExp, mul_assoc]

private theorem leviSlicePoint_add (m : P.leviGroup.zeroGroup) (Y Z : P.splitZeroPart) :
    P.leviSlicePoint m (Y + Z) = (P.splitZeroExp Z : R.zeroGroup) * P.leviSlicePoint m Y := by
  unfold leviSlicePoint
  rw [add_comm, P.splitZeroExp_add, ← mul_assoc, (P.commute_leviZeroInclusion_splitZeroExp m Z).eq, mul_assoc]

private local instance : NormedSpace ℝ P.splitZeroPart := Submodule.normedSpace P.splitZeroPart

private theorem contDiff_leviSlicePoint {F : R.zeroGroup → ℂ} (hF : R.IsSmoothOnZeroGroup F)
    (m : P.leviGroup.zeroGroup) :
    ContDiff ℝ ∞ (fun p : P.leviGroup.zeroGroupLieAlgebra × P.splitZeroPart =>
      F (P.leviSlicePoint (m * P.leviGroup.zeroGroupExp p.1) p.2)) := by
  let : NormedSpace ℝ P.splitZeroPart := Submodule.normedSpace P.splitZeroPart
  let e := zeroRangeEquiv R
  let h := zeroExpStructure R
  let := h.chartedSpace
  let := h.lieGroup ∞
  have hl := P.leviZeroLieInclusion.toContinuousLinearMap.contDiff.comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : P.leviGroup.zeroGroupLieAlgebra × P.splitZeroPart → _))
  let splitInclusion : P.splitZeroPart →L[ℝ] R.zeroGroupLieAlgebra :=
    P.splitZeroLieInclusion.toContinuousLinearMap
  have hsplit : ContDiff ℝ ∞ (fun Y : P.splitZeroPart => splitInclusion Y) :=
    @ContinuousLinearMap.contDiff ℝ P.splitZeroPart R.zeroGroupLieAlgebra _ _
      (Submodule.normedSpace P.splitZeroPart) _ _ ∞ splitInclusion
  have hp : ContDiff ℝ ∞ (Prod.snd : P.leviGroup.zeroGroupLieAlgebra × P.splitZeroPart →
      P.splitZeroPart) := contDiff_snd
  have hs := hsplit.comp hp
  have hg := (contMDiff_const (c := e (P.leviZeroInclusion m))).mul (h.contMDiff_expG_comp hl)
    |>.mul (h.contMDiff_expG_comp hs)
  have hf := ((contMDiff_comp_zeroRangeEquiv_symm R hF).comp hg).contDiff
  simpa only [Function.comp_def, Pi.mul_apply, LinearMap.coe_toContinuousLinearMap', leviSlicePoint,
    P.leviZeroInclusion.map_mul, leviZeroInclusion_zeroGroupExp, ← P.zeroGroupExp_splitZeroLieInclusion,
    e, h, splitInclusion, ← zeroRangeEquiv_zeroGroupExp, ← map_mul (zeroRangeEquiv R),
    ContinuousMulEquiv.symm_apply_apply] using hf

/-- The parabolic half sum restricted to the split directions of the slice. -/
def splitZeroRho : P.splitZeroPart →ₗ[ℝ] ℝ :=
  P.rho.comp P.splitZeroPart.subtype

/-- The operator on the integrand giving a split derivative of the normalized constant term. -/
def splitConstantTermDerivative (V : P.splitZeroPart) (F : R.zeroGroup → ℂ) : R.zeroGroup → ℂ :=
  R.rightInvariantDerivative (P.splitZeroLieInclusion V) F + (P.splitZeroRho V : ℂ) • F

theorem mixedInvariantDerivative_rightInvariantDerivative
    (left right : List R.zeroGroupLieAlgebra) (X : R.zeroGroupLieAlgebra) (F : R.zeroGroup → ℂ) :
    R.mixedInvariantDerivative left right (R.rightInvariantDerivative X F) =
      R.mixedInvariantDerivative left (right ++ [X]) F := by
  simp only [mixedInvariantDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]

theorem schwartzSpace_rightInvariantDerivative (d : R.IwasawaCoordinates)
    {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F) (X : R.zeroGroupLieAlgebra) :
    schwartzSpace d (R.rightInvariantDerivative X F) := by
  have hSmooth := (rightInvariantOperator R X ⟨F, hF.1⟩).2
  rw [coe_rightInvariantOperator] at hSmooth
  refine ⟨hSmooth, fun left right r hr => ?_⟩
  simpa only [schwartzDerivativeSeminorm, mixedInvariantDerivative_rightInvariantDerivative] using
    hF.2 left (right ++ [X]) r hr

theorem schwartzSpace_splitConstantTermDerivative (d : R.IwasawaCoordinates)
    {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F) (V : P.splitZeroPart) :
    schwartzSpace d (P.splitConstantTermDerivative V F) :=
  (schwartzSubmodule d).add_mem (schwartzSpace_rightInvariantDerivative d hF _)
    ((schwartzSubmodule d).smul_mem _ hF)

theorem schwartzSpace_foldr_splitConstantTermDerivative (d : R.IwasawaCoordinates)
    {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F) (w : List P.splitZeroPart) :
    schwartzSpace d (w.foldr P.splitConstantTermDerivative F) := by
  induction w with
  | nil => exact hF
  | cons V w ih => exact P.schwartzSpace_splitConstantTermDerivative d ih V

variable [MeasurableSpace P.nilradicalSubgroup] (μN : Measure P.nilradicalSubgroup)

/-- The Levi zero group slice of the normalized constant term at `Y`. -/
def constantTermSlice (F : R.zeroGroup → ℂ) (Y : P.splitZeroPart) (m : P.leviGroup.zeroGroup) : ℂ :=
  P.constantTerm μN F (P.leviZeroToSlice m * P.splitZeroExp Y)

theorem constantTermSlice_eq (F : R.zeroGroup → ℂ) (Y : P.splitZeroPart) (m : P.leviGroup.zeroGroup) :
    P.constantTermSlice μN F Y m =
      (Real.exp (-P.splitZeroRho Y) : ℂ) * P.nilradicalIntegral μN F (P.leviSlicePoint m Y) := by
  have hm := P.splitCoord_mul_splitPartExp (m := (m : P.leviSubgroup))
    (show ((m : P.leviSubgroup) : G) ∈ P.zeroLeviSubgroup from ⟨(m : P.leviSubgroup).2, m.2⟩)
    (Y : P.splitPart)
  change (Real.exp (-P.rho (P.splitCoord ((m : P.leviSubgroup) * P.splitPartExp (Y : P.splitPart)))) : ℂ) *
    P.nilradicalIntegral μN F (P.leviSlicePoint m Y) =
      (Real.exp (-P.rho (Y : P.splitPart)) : ℂ) * P.nilradicalIntegral μN F (P.leviSlicePoint m Y)
  rw [hm]

variable [BorelSpace P.nilradicalSubgroup]
  (d : R.IwasawaCoordinates) {s : ℝ} (hs : 0 ≤ s)
  (hN : Integrable (fun n : P.nilradicalSubgroup => sphericalDecayWeight d s (n : G)) μN)

include hs hN in
theorem contDiff_constantTermSlice {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F)
    (m : P.leviGroup.zeroGroup) :
    ContDiff ℝ ∞ (fun p : P.leviGroup.zeroGroupLieAlgebra × P.splitZeroPart =>
      P.constantTermSlice μN F p.2 (m * P.leviGroup.zeroGroupExp p.1)) := by
  let : NormedSpace ℝ P.splitZeroPart := Submodule.normedSpace P.splitZeroPart
  have hI : R.IsSmoothOnZeroGroup (P.nilradicalIntegral μN F) :=
    (P.nilradicalIntegral_smooth_leftInvariantDerivative μN d hs hN hF [] []).1
  let rho : P.splitZeroPart →L[ℝ] ℝ := P.splitZeroRho.toContinuousLinearMap
  have hρ : ContDiff ℝ ∞ (fun Y : P.splitZeroPart => rho Y) :=
    @ContinuousLinearMap.contDiff ℝ P.splitZeroPart ℝ _ _
      (Submodule.normedSpace P.splitZeroPart) _ _ ∞ rho
  have hp : ContDiff ℝ ∞ (Prod.snd : P.leviGroup.zeroGroupLieAlgebra × P.splitZeroPart →
      P.splitZeroPart) := contDiff_snd
  have hweight := Complex.ofRealCLM.contDiff.comp (hρ.comp hp).neg.exp
  simpa only [constantTermSlice_eq, Function.comp_def, Complex.ofRealCLM_apply, rho,
    LinearMap.coe_toContinuousLinearMap'] using hweight.mul (P.contDiff_leviSlicePoint hI m)

include hs hN in
theorem isSmoothOnZeroGroup_constantTermSlice {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F)
    (Y : P.splitZeroPart) :
    P.leviGroup.IsSmoothOnZeroGroup (P.constantTermSlice μN F Y) := fun m =>
  ((P.contDiff_constantTermSlice μN d hs hN hF m).comp (contDiff_id.prodMk contDiff_const)).contDiffAt

private theorem zeroGroupExp_zero (R : RealReductiveGroup 𝔸 G) :
    R.zeroGroupExp 0 = 1 := by simp [zeroGroupExp]

include hs hN in
theorem contDiff_constantTermSlice_split {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F)
    (m : P.leviGroup.zeroGroup) :
    ContDiff ℝ ∞ (fun Y : P.splitZeroPart => P.constantTermSlice μN F Y m) := by
  simpa only [Function.comp_def, zeroGroupExp_zero, mul_one, id_eq] using
    (P.contDiff_constantTermSlice μN d hs hN hF m).comp
      ((contDiff_const (c := (0 : P.leviGroup.zeroGroupLieAlgebra))).prodMk contDiff_id)

include hs hN in
theorem leftInvariantDerivative_constantTermSlice
    {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F) (left right : List R.zeroGroupLieAlgebra)
    (Y : P.splitZeroPart) (X : P.leviGroup.zeroGroupLieAlgebra) :
    P.leviGroup.leftInvariantDerivative X
      (P.constantTermSlice μN (R.mixedInvariantDerivative left right F) Y) =
      P.constantTermSlice μN (R.mixedInvariantDerivative (P.leviZeroLieInclusion X :: left) right F) Y := by
  funext m
  simp only [leftInvariantDerivative, constantTermSlice_eq, P.leviSlicePoint_mul_exp, map_smul]
  rw [deriv_const_mul_field]
  exact congrArg ((Real.exp (-P.splitZeroRho Y) : ℂ) * ·)
    (congrFun ((P.nilradicalIntegral_smooth_leftInvariantDerivative μN d hs hN hF left right).2
      (P.leviZeroLieInclusion X)) (P.leviSlicePoint m Y))

omit [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup] in
private theorem inclusion_nilradicalConj_mul (z : P.leviSlice) (n : P.nilradicalSubgroup)
    (x : R.zeroGroup) :
    Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup
          (P.nilradicalConj ⟨((z : R.zeroGroup) : G), z.2⟩ n) * ((z : R.zeroGroup) * x) =
      (z : R.zeroGroup) * (Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup n * x) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inclusion, P.coe_nilradicalConj]
  group

variable [μN.IsHaarMeasure]

include hs hN in
theorem rightInvariantDerivative_constantTermSlice
    {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F)
    (Y : P.splitZeroPart) (X : P.leviGroup.zeroGroupLieAlgebra) :
    P.leviGroup.rightInvariantDerivative X (P.constantTermSlice μN F Y) =
      P.constantTermSlice μN (R.rightInvariantDerivative (P.leviZeroLieInclusion X) F) Y := by
  funext m
  let x := P.leviSlicePoint m Y
  have hcurve (t : ℝ) :
      P.constantTermSlice μN F Y (P.leviGroup.zeroGroupExp (t • X) * m) =
        (Real.exp (-P.splitZeroRho Y) : ℂ) *
          ∫ n : P.nilradicalSubgroup,
            F (R.zeroGroupExp (t • P.leviZeroLieInclusion X) *
              (Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup n * x)) ∂μN := by
    let m' := P.leviGroup.zeroGroupExp (t • X)
    let z := P.leviZeroToSlice m'
    have h := P.integral_nilradicalConj_of_mem_zeroLeviSubgroup μN (z := (m' : P.leviSubgroup))
      ⟨(m' : P.leviSubgroup).2, m'.2⟩
      (fun n => F (Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup n *
        ((z : R.zeroGroup) * x)))
    have he : (z : R.zeroGroup) = R.zeroGroupExp (t • P.leviZeroLieInclusion X) := by
      change P.leviZeroInclusion (P.leviGroup.zeroGroupExp (t • X)) = _
      rw [leviZeroInclusion_zeroGroupExp, map_smul]
    rw [constantTermSlice_eq, P.leviSlicePoint_exp_mul, map_smul, ← he]
    congr 1
    change (∫ n, F (Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup n *
      ((z : R.zeroGroup) * x)) ∂μN) = _
    rw [← h]
    apply integral_congr_ae (ae_of_all _ fun n => ?_)
    exact congrArg F (P.inclusion_nilradicalConj_mul z n x)
  rw [rightInvariantDerivative, show (fun t : ℝ =>
    P.constantTermSlice μN F Y (P.leviGroup.zeroGroupExp (t • X) * m)) = _ from funext hcurve,
    deriv_const_mul_field, constantTermSlice_eq,
    (P.hasDerivAt_integral_zeroGroupExp_mul μN d hs hN hF (P.leviZeroLieInclusion X) x).deriv]

private theorem constantTermSlice_add_smul (F : R.zeroGroup → ℂ) (m : P.leviGroup.zeroGroup)
    (Y V : P.splitZeroPart) (t : ℝ) :
    P.constantTermSlice μN F (Y + t • V) m =
      (Real.exp (-P.splitZeroRho Y + t * P.splitZeroRho V) : ℂ) *
        ∫ n : P.nilradicalSubgroup,
          F (R.zeroGroupExp (t • P.splitZeroLieInclusion V) *
            (Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup n * P.leviSlicePoint m Y)) ∂μN := by
  let Z := t • V
  let z := P.splitZeroExp Z
  let x := P.leviSlicePoint m Y
  let f (n : P.nilradicalSubgroup) :=
    F (Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup n * ((z : R.zeroGroup) * x))
  let g (n : P.nilradicalSubgroup) :=
    F ((z : R.zeroGroup) * (Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup n * x))
  have hConj : ∫ n, g n ∂μN = Real.exp (-(2 * P.splitZeroRho Z)) • ∫ n, f n ∂μN := by
    refine (integral_congr_ae (ae_of_all _ fun n => ?_)).trans
      (P.integral_nilradicalConj_splitPartExp μN (Z : P.splitPart) f)
    exact congrArg F (P.inclusion_nilradicalConj_mul z n x).symm
  have he : R.zeroGroupExp (t • P.splitZeroLieInclusion V) = (z : R.zeroGroup) := by
    rw [← map_smul, P.zeroGroupExp_splitZeroLieInclusion]
  have hρ : (-P.splitZeroRho Y + t * P.splitZeroRho V) + -(2 * P.splitZeroRho Z) =
      -P.splitZeroRho (Y + Z) := by
    simp only [Z, map_add, map_smul, smul_eq_mul]
    ring
  rw [constantTermSlice_eq, P.leviSlicePoint_add, he]
  change (Real.exp (-P.splitZeroRho (Y + Z)) : ℂ) * (∫ n, f n ∂μN) =
    (Real.exp (-P.splitZeroRho Y + t * P.splitZeroRho V) : ℂ) * ∫ n, g n ∂μN
  rw [hConj, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, hρ]

include hs hN in
theorem hasDerivAt_constantTermSlice_split {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F)
    (m : P.leviGroup.zeroGroup) (Y V : P.splitZeroPart) :
    HasDerivAt (fun t : ℝ => P.constantTermSlice μN F (Y + t • V) m)
      (P.constantTermSlice μN (P.splitConstantTermDerivative V F) Y m) 0 := by
  let x := P.leviSlicePoint m Y
  let X := P.splitZeroLieInclusion V
  let ρ := P.splitZeroRho V
  have hExp : HasDerivAt (fun t : ℝ => (Real.exp (-P.splitZeroRho Y + t * ρ) : ℂ))
      ((Real.exp (-P.splitZeroRho Y) : ℂ) * (ρ : ℂ)) 0 := by
    simpa only [id_eq, one_mul, zero_mul, add_zero, Complex.ofReal_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const ρ).const_add (-P.splitZeroRho Y)).exp.ofReal_comp
  have hI := P.hasDerivAt_integral_zeroGroupExp_mul μN d hs hN hF X x
  have hFint := P.integrable_nilradicalTranslate μN d hs hN hF x
  have hRint := P.integrable_nilradicalTranslate μN d hs hN
    (schwartzSpace_rightInvariantDerivative d hF X) x
  rw [show (fun t : ℝ => P.constantTermSlice μN F (Y + t • V) m) = _
    from funext (P.constantTermSlice_add_smul μN F m Y V)]
  convert hExp.mul hI using 1
  rw [constantTermSlice_eq]
  change (Real.exp (-P.splitZeroRho Y) : ℂ) *
      (∫ n, (R.rightInvariantDerivative X F + (ρ : ℂ) • F)
        (Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup n * x) ∂μN) = _
  simp only [Pi.add_apply, Pi.smul_apply, zero_smul, zeroGroupExp_zero, one_mul, zero_mul, add_zero,
    nilradicalIntegral]
  rw [integral_add hRint (hFint.fun_smul (ρ : ℂ)), integral_smul, smul_eq_mul]
  ring

include hs hN in
theorem fderiv_constantTermSlice_split {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F)
    (m : P.leviGroup.zeroGroup) (Y V : P.splitZeroPart) :
    fderiv ℝ (fun y => P.constantTermSlice μN F y m) Y V =
      P.constantTermSlice μN (P.splitConstantTermDerivative V F) Y m := by
  have hDiff := (P.contDiff_constantTermSlice_split μN d hs hN hF m).differentiable
    (by simp : (∞ : ℕ∞ω) ≠ 0) Y
  exact (@DifferentiableAt.lineDeriv_eq_fderiv ℝ _ ℂ _ _
    P.splitZeroPart _ (Submodule.normedSpace P.splitZeroPart) _ Y V hDiff).symm.trans
    (P.hasDerivAt_constantTermSlice_split μN d hs hN hF m Y V).deriv

include hs hN in
theorem iteratedFDeriv_constantTermSlice_split {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F)
    (m : P.leviGroup.zeroGroup) (k : ℕ) (w : Fin k → P.splitZeroPart) (Y : P.splitZeroPart) :
    iteratedFDeriv ℝ k (fun y => P.constantTermSlice μN F y m) Y w =
      P.constantTermSlice μN ((List.ofFn w).foldr P.splitConstantTermDerivative F) Y m := by
  induction k generalizing Y with
  | zero => rw [iteratedFDeriv_zero_apply, List.ofFn_zero, List.foldr_nil]
  | succ k ih =>
    have hSmooth := P.contDiff_constantTermSlice_split μN d hs hN hF m
    have hDiff := hSmooth.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top k) Y
    rw [hDiff.iteratedFDeriv_succ_apply_left', List.ofFn_succ, List.foldr_cons]
    rw [show (fun y => iteratedFDeriv ℝ k (fun y' => P.constantTermSlice μN F y' m) y (Fin.tail w)) =
      (fun y => P.constantTermSlice μN ((List.ofFn (Fin.tail w)).foldr P.splitConstantTermDerivative F)
        y m) from funext (ih (Fin.tail w))]
    exact P.fderiv_constantTermSlice_split μN d hs hN
      (P.schwartzSpace_foldr_splitConstantTermDerivative d hF _) m Y (w 0)

include hs hN in
theorem mixedInvariantDerivative_constantTermSlice {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F)
    (Y : P.splitZeroPart) (left right : List P.leviGroup.zeroGroupLieAlgebra) :
    P.leviGroup.mixedInvariantDerivative left right (P.constantTermSlice μN F Y) =
      P.constantTermSlice μN
        (R.mixedInvariantDerivative (left.map P.leviZeroLieInclusion) (right.map P.leviZeroLieInclusion)
          F) Y := by
  have hRight (right : List P.leviGroup.zeroGroupLieAlgebra) :
      let right' := right.map P.leviZeroLieInclusion
      schwartzSpace d (R.mixedInvariantDerivative [] right' F) ∧
        right.foldr P.leviGroup.rightInvariantDerivative (P.constantTermSlice μN F Y) =
          P.constantTermSlice μN (R.mixedInvariantDerivative [] right' F) Y := by
    induction right with
    | nil => exact ⟨hF, rfl⟩
    | cons X right ih =>
      refine ⟨schwartzSpace_rightInvariantDerivative d ih.1 (P.leviZeroLieInclusion X), ?_⟩
      exact (congrArg (P.leviGroup.rightInvariantDerivative X) ih.2).trans
        (P.rightInvariantDerivative_constantTermSlice μN d hs hN ih.1 Y X)
  change left.foldr P.leviGroup.leftInvariantDerivative
      (right.foldr P.leviGroup.rightInvariantDerivative (P.constantTermSlice μN F Y)) = _
  rw [(hRight right).2]
  induction left with
  | nil => rfl
  | cons X left ih =>
    exact (congrArg (P.leviGroup.leftInvariantDerivative X) ih).trans
      (P.leftInvariantDerivative_constantTermSlice μN d hs hN hF
        (left.map P.leviZeroLieInclusion) (right.map P.leviZeroLieInclusion) Y X)

end ParabolicPair

end Langlands.RealReductive
