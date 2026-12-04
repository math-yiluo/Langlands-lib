import Langlands.Automorphic.DivisionZeta.AdelicTwist
import Langlands.Automorphic.DivisionGlobalZetaFourier
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Global.AdelicGroupHaarMeasure
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.RankinSelberg.EqualAnalyticThetaRealBound

/-! # Poisson summation on the division algebra -/

noncomputable section

set_option autoImplicit false

open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical ENNReal Matrix TensorProduct

namespace Langlands.Automorphic.DivisionZeta

/- Under `Nontrivial A` the instance `Module.FaithfullyFlat.instOfNontrivialOfFree` would give a
second proof of `Module.Free F A`, and hence a second elaboration of the group scheme
`FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`.  The two are definitionally equal, but the
group scheme is reducible and unifying them unfolds its construction; keep the instance path used
by the definitions of the statement module. -/
attribute [-instance] Module.FaithfullyFlat.instOfNontrivialOfFree

open Global GroupScheme CentralSimple
open Langlands.Automorphic.CuspidalL2
open Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A]
  [FiniteDimensional F A]

local notation "R" => Adeles F
local notation "B" => AdelicAlgebra F A
local notation "d" => Module.finrank F A
local notation "b" => Module.finBasis F A
local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "P" => AdelicGroupPoints F G
local notation "Γ" => RationalGroupPoints F G
local notation "ι" => Langlands.GeneralLinear.inverseTranspose d R

/-- The rational coefficient points of the unit scheme as units of the original algebra. -/
def rationalUnitEquiv : Γ ≃* Aˣ :=
  (FiniteAlgebraUnits.affinePointsEquiv (b) (CommAlgCat.of F F)).trans
    (Units.mapEquiv (Algebra.TensorProduct.lid F A).toMulEquiv)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The principal adelic point is the scalar extension of the rational algebra element. -/
theorem adelicUnitEquiv_rational (q : Γ) :
    (adelicUnitEquiv F A (AdelicGroupPoints.rational F G q) : B) =
      (1 : R) ⊗ₜ[F] (rationalUnitEquiv F A q : A) := by
  let f := CommAlgCat.ofHom (Algebra.ofId F R)
  change ((FiniteAlgebraUnits.affinePointsEquiv (b) (CommAlgCat.of F R))
    ((G).affinePointMap f q) : B) = _
  rw [GroupScheme.affinePointMap_apply, FiniteAlgebraUnits.affinePointsEquiv_naturality]
  have hr : (rationalUnitEquiv F A q : A) = Algebra.TensorProduct.lid F A
      ((FiniteAlgebraUnits.affinePointsEquiv (b) (CommAlgCat.of F F) q : F ⊗[F] A)) := rfl
  rw [hr]
  generalize ((FiniteAlgebraUnits.affinePointsEquiv (b) (CommAlgCat.of F F)) q :
      (F ⊗[F] A)ˣ) = z
  change Algebra.TensorProduct.map (Algebra.ofId F R) (AlgHom.id F A) (z : F ⊗[F] A) =
    (1 : R) ⊗ₜ[F] Algebra.TensorProduct.lid F A (z : F ⊗[F] A)
  generalize (z : F ⊗[F] A) = w
  induction w using TensorProduct.inductionOn with
  | tmul r a =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.ofId_apply, AlgHom.id_apply,
      Algebra.TensorProduct.lid_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]

private def rationalRowEquiv : A ≃ RatRow F d :=
  (b).equivFun.toEquiv.trans
    { toFun := fun x => Matrix.of fun _ => x
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := fun x => Matrix.ext fun i j =>
        congrArg (fun k : Fin 1 => x k j) (Subsingleton.elim 0 i) }

omit [NumberField F] in
private theorem rationalRowEquiv_zero : rationalRowEquiv F A 0 = 0 := by
  apply Matrix.ext
  intro i j
  change (b).equivFun (0 : A) j = 0
  simp

private theorem ratRow_rationalRowEquiv (a : A) :
    ratRow F d (rationalRowEquiv F A a) = rowCoordinates F A ((1 : R) ⊗ₜ[F] a) := by
  apply Matrix.ext
  intro i j
  change algebraMap F R ((b).repr a j) = ((b).baseChange R).repr ((1 : R) ⊗ₜ[F] a) j
  rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

local instance rationalPointsCountable : Countable Γ := by
  let := numberField_countable F
  let : Countable A := (b).equivFun.injective.countable
  let : Countable Aˣ := Units.val_injective.countable
  exact (rationalUnitEquiv F A).injective.countable

/-- A test on the adelic algebra pulled back to adelic rows. -/
def rowTest (Φ : B → ℂ) : RowVector F d → ℂ := Φ ∘ (rowCoordinates F A).symm

@[simp] theorem rowTest_zero (Φ : B → ℂ) : rowTest F A Φ 0 = Φ 0 := by
  change Φ ((rowCoordinates F A).symm 0) = Φ 0
  congr 1
  rw [Equiv.symm_apply_eq]
  apply Matrix.ext
  intro i j
  change (0 : R) = ((b).baseChange R).repr 0 j
  simp

/-- The nonzero theta kernel on two adelic unit group points. -/
def divisionTheta (Φ : B → ℂ) (x y : P) : ℂ :=
  ∑' q : Γ, Φ (adelicUnitEquiv F A (x⁻¹ * AdelicGroupPoints.rational F G q * y) : B)

/-- The sum of the extended norms of the nonzero theta terms. -/
def divisionThetaNorm (Φ : B → ℂ) (x y : P) : ℝ≥0∞ :=
  ∑' q : Γ, ‖Φ (adelicUnitEquiv F A (x⁻¹ * AdelicGroupPoints.rational F G q * y) : B)‖ₑ

theorem enorm_divisionTheta_le (Φ : B → ℂ) (x y : P) :
    ‖divisionTheta F A Φ x y‖ₑ ≤ divisionThetaNorm F A Φ x y := by
  unfold divisionTheta divisionThetaNorm
  exact enorm_tsum_le_tsum_enorm

/-- A continuous adelic row test evaluates continuously on adelic unit points. -/
theorem continuous_unitTest {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ)) :
    Continuous (fun g : P => Φ (adelicUnitEquiv F A g : B)) := by
  refine (hΦ.comp (continuous_adelicUnit_row F A)).congr fun g => ?_
  simp only [rowTest, Function.comp_apply, Equiv.symm_apply_apply]

section Measurability

theorem stronglyMeasurable_divisionTheta {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ)) :
    StronglyMeasurable (fun p : P × P => divisionTheta F A Φ p.1 p.2) := by
  unfold divisionTheta
  refine StronglyMeasurable.tsum fun q => ?_
  exact ((continuous_unitTest F A hΦ).comp
    ((continuous_fst.inv.mul continuous_const).mul continuous_snd)).stronglyMeasurable

theorem measurable_divisionThetaNorm {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ)) :
    Measurable (fun p : P × P => divisionThetaNorm F A Φ p.1 p.2) := by
  unfold divisionThetaNorm
  refine (StronglyMeasurable.tsum fun q => ?_).measurable
  exact ((continuous_unitTest F A hΦ).comp
    ((continuous_fst.inv.mul continuous_const).mul continuous_snd)).enorm.stronglyMeasurable

end Measurability

variable [Nontrivial A] (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)

private def nonzeroRationalRowEquiv : Γ ≃ {r : RatRow F d // r ≠ 0} :=
  (rationalUnitEquiv F A).toEquiv.trans
    (Equiv.ofBijective
      (fun a : Aˣ => ⟨rationalRowEquiv F A (a : A), fun h => a.ne_zero <|
        (rationalRowEquiv F A).injective (h.trans (rationalRowEquiv_zero F A).symm)⟩)
      ⟨fun _ _ h => Units.ext ((rationalRowEquiv F A).injective (congrArg Subtype.val h)),
        fun ⟨r, hr⟩ => by
          let a := (rationalRowEquiv F A).symm r
          have ha : a ≠ 0 := by
            intro hz
            have := (rationalRowEquiv F A).apply_symm_apply r
            change rationalRowEquiv F A a = r at this
            rw [hz, rationalRowEquiv_zero F A] at this
            exact hr this.symm
          obtain ⟨u, hu⟩ := hdiv a ha
          refine ⟨u, Subtype.ext ?_⟩
          show rationalRowEquiv F A (u : A) = r
          rw [hu, Equiv.apply_symm_apply]⟩)

variable [Algebra.IsCentral F A] [IsSimpleRing A]

local notation "C" => adelicTraceGram F A hdiv
local notation "T" => adelicTwist F A hdiv

private theorem row_rationalTerm (Φ : B → ℂ) (x y : P) (q : Γ) :
    rowTest F A Φ (ratRow F d (nonzeroRationalRowEquiv F A hdiv q).val * (T x y).val) =
      Φ (adelicUnitEquiv F A (x⁻¹ * AdelicGroupPoints.rational F G q * y) : B) := by
  change rowTest F A Φ (ratRow F d (rationalRowEquiv F A (rationalUnitEquiv F A q : A)) *
    (T x y).val) = _
  rw [ratRow_rationalRowEquiv F A, row_adelicTwist F A hdiv]
  simp only [rowTest, Function.comp_apply, Equiv.symm_apply_apply, map_mul, map_inv, Units.val_mul,
    adelicUnitEquiv_rational F A]

theorem divisionTheta_eq_thetaSum (Φ : B → ℂ) (x y : P) :
    divisionTheta F A Φ x y = thetaSum F d (rowTest F A Φ) (T x y) := by
  let g : RatRow F d → ℂ := fun r => rowTest F A Φ (ratRow F d r * (T x y).val)
  calc divisionTheta F A Φ x y
      = ∑' q : Γ, g (nonzeroRationalRowEquiv F A hdiv q).val :=
        tsum_congr fun q => (row_rationalTerm F A hdiv Φ x y q).symm
    _ = ∑' r : {r : RatRow F d // r ≠ 0}, g r.val :=
        (nonzeroRationalRowEquiv F A hdiv).tsum_eq (fun r => g r.val)
    _ = ∑' r : RatRow F d, ({r : RatRow F d | r ≠ 0} : Set (RatRow F d)).indicator g r :=
        tsum_subtype {r : RatRow F d | r ≠ 0} g
    _ = thetaSum F d (rowTest F A Φ) (T x y) := by
        unfold thetaSum
        refine tsum_congr fun r => ?_
        by_cases hr : r = 0
        · simp [hr]
        · simp [hr, g]

theorem divisionThetaNorm_eq_thetaNorm (Φ : B → ℂ) (x y : P) :
    divisionThetaNorm F A Φ x y = thetaNorm F d (rowTest F A Φ) (T x y) := by
  let g : RatRow F d → ℝ≥0∞ := fun r => ‖rowTest F A Φ (ratRow F d r * (T x y).val)‖ₑ
  calc divisionThetaNorm F A Φ x y
      = ∑' q : Γ, g (nonzeroRationalRowEquiv F A hdiv q).val :=
        tsum_congr fun q => congrArg (‖·‖ₑ) (row_rationalTerm F A hdiv Φ x y q).symm
    _ = ∑' r : {r : RatRow F d // r ≠ 0}, g r.val :=
        (nonzeroRationalRowEquiv F A hdiv).tsum_eq (fun r => g r.val)
    _ = ∑' r : RatRow F d, ({r : RatRow F d | r ≠ 0} : Set (RatRow F d)).indicator g r :=
        tsum_subtype {r : RatRow F d | r ≠ 0} g
    _ = thetaNorm F d (rowTest F A Φ) (T x y) := by
        unfold thetaNorm
        refine tsum_congr fun r => ?_
        by_cases hr : r = 0
        · simp [hr]
        · simp [hr, g]

local instance compactAdeleQuotient : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F

omit [Nontrivial A] [Algebra.IsCentral F A] [IsSimpleRing A] in
theorem rowTest_properties {Φ : B → ℂ} (hΦ : IsSchwartzBruhat F A Φ) :
    Continuous (rowTest F A Φ) ∧ IsRowDominated F d (rowTest F A Φ) := by
  have h := schwartzBruhat_properties F d (Φ := rowTest F A Φ) hΦ
  exact ⟨h.1, h.2.2⟩

theorem rowTest_fourier (Φ : B → ℂ) (z : RowVector F d) :
    rowTest F A (fourier F A Φ) z =
      fourierTransform F d (standardCharacter F) (rowTest F A Φ) (z * (C).val) := by
  change fourier F A Φ ((rowCoordinates F A).symm z) = _
  rw [fourier_eq_row F A hdiv, Equiv.apply_symm_apply]
  rfl

include hdiv in
theorem rowTest_fourier_properties {Φ : B → ℂ} (hΦ : IsSchwartzBruhat F A Φ) :
    Continuous (rowTest F A (fourier F A Φ)) ∧
      IsRowDominated F d (rowTest F A (fourier F A Φ)) := by
  have he : rowTest F A (fourier F A Φ) =
      fun z => fourierTransform F d (standardCharacter F) (rowTest F A Φ) (z * (C).val) :=
    funext (rowTest_fourier F A hdiv Φ)
  rw [he]
  have h := fourierTransform_properties F d _ (isStandardStandardCharacter F)
    (Φ := rowTest F A Φ) hΦ
  exact ⟨h.1.comp (continuous_id.matrix_mul continuous_const),
    IsRowDominated.comp_mul F d h.2 C⟩

private theorem thetaSum_rowTest_fourier (Φ : B → ℂ) (M : AdelicGL F d) :
    thetaSum F d (rowTest F A (fourier F A Φ)) M =
      thetaSum F d (fourierTransform F d (standardCharacter F) (rowTest F A Φ)) (M * C) := by
  unfold thetaSum
  refine tsum_congr fun r => ?_
  rw [rowTest_fourier F A hdiv, Units.val_mul, Matrix.mul_assoc]

/-- Poisson summation switches the two variables of the nonzero theta kernel and retains
both zero terms. -/
theorem divisionTheta_poisson {Φ : B → ℂ} (hΦ : IsSchwartzBruhat F A Φ) (x y : P) :
    divisionTheta F A Φ x y + Φ 0 = ((absDet F d (T x y))⁻¹ : ℂ) *
      (divisionTheta F A (fourier F A Φ) y x + fourier F A Φ 0) := by
  have hP := thetaSum_poisson F d _ (isStandardStandardCharacter F) (Φ := rowTest F A Φ) hΦ
    (T x y)
  have hz : fourier F A Φ 0 = fourierTransform F d (standardCharacter F) (rowTest F A Φ) 0 := by
    have h := rowTest_fourier F A hdiv Φ 0
    rwa [rowTest_zero, Matrix.zero_mul] at h
  obtain ⟨c, hc⟩ : ∃ c : RationalGL F d, AdelicGL.rational F d c = C := ⟨_, rfl⟩
  rw [divisionTheta_eq_thetaSum F A hdiv, divisionTheta_eq_thetaSum F A hdiv,
    thetaSum_rowTest_fourier F A hdiv, adelicTwist_swap F A hdiv, ← hc,
    thetaSum_rational_mul, hz]
  rw [rowTest_zero] at hP
  exact hP

end Langlands.Automorphic.DivisionZeta
