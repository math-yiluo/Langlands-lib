import Langlands.Shimura.PEL.HarrisKottwitzAutomorphicScaleTwist
import Langlands.Shimura.PEL.HarrisCentralAverage
import Langlands.Shimura.PEL.HarrisFiniteVectorsNontrivial
import Langlands.Shimura.Unitary.SimilitudeAutomorphicJointRealization

/-! # Character forms realized by a canonical Hilbert summand -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions Langlands.FiniteVectors
open Langlands.Shimura.KottwitzGlobal Langlands.Shimura.KottwitzReal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "z" => D.positiveRealScalarStabilizer C

private theorem mem_automorphicCharacterForms_one_of_leftInvariant (hD : D.IsDivision)
    (hG : IsConnectedReductive G) (f : D.automorphicForms C)
    (hf : IsLeftInvariantUnder ℚ G (canonicalRationalSubgroup ℚ G)
      ((f : D.AdelicPoints → ℂ) ∘ D.adelicPointsContinuousEquiv)) :
    f ∈ D.automorphicCharacterForms C z 1 := by
  intro r
  change D.automorphicKAction C (z r) f = ((1 : ℂˣ) : ℂ) • f
  simp only [Units.val_one, one_smul]
  apply D.automorphicEvaluation_injective C
  funext p
  change (D.automorphicKAction C (z r) f).val p = f.val p
  rw [automorphicKAction_apply_coe]
  let e := D.adelicPointsContinuousEquiv
  let a := e.symm (scalarPoint σ r.val, 1)
  have ha : a ∈ canonicalSubgroup ℚ G :=
    (D.mem_canonicalSubgroup_iff_scalar hD hG a).mpr ⟨r, e.apply_symm_apply _⟩
  have hle : canonicalSubgroup ℚ G ≤ canonicalRationalSubgroup ℚ G := le_sup_left
  have hi := hf a (hle ha) (e.symm p)
  change f.val (e (a * e.symm p)) = f.val (e (e.symm p)) at hi
  have hea : e a = (scalarPoint σ r.val, 1) := e.apply_symm_apply _
  simp only [_root_.map_mul, hea, e.apply_symm_apply] at hi
  have hComm := Subgroup.mem_center_iff.mp (scalarCentral σ r.val).property p.1
  have hprod : (scalarPoint σ r.val, 1) * p = (p.1 * (z r).val, p.2) :=
    Prod.ext hComm.symm (one_mul p.2)
  rwa [hprod] at hi

namespace JointAutomorphicFormsRealization

variable {D C} {hG : IsConnectedReductive D.rationalGroupScheme}
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  {N d : ℕ} {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}
  (J : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V)
  (hD : D.IsDivision)
  (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ) (hχ : Continuous χ)

local notation "ε" => inversePositiveScaleCharacter σ χ

/-- Multiply the canonical representatives of the finite vectors by the inverse adelic
scale character to obtain automorphic forms with the inverse positive scalar character. -/
def inverseScaleForms :
    ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀) →ₗ[ℂ] D.automorphicCharacterForms C z ε :=
  (D.inverseAdelicScaleTwist C χ hχ).comp
    (J.toForms.codRestrict _ fun w =>
      D.mem_automorphicCharacterForms_one_of_leftInvariant C hD hG _ (J.automorphic w).2)

@[simp] theorem inverseScaleForms_apply (w : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀))
    (p : D.AdelicPoints) :
    (J.inverseScaleForms hD χ hχ w).val.val p =
      (adelicScaleCharacter σ χ⁻¹ p : ℂ) * (J.toForms w).val p :=
  rfl

variable [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)]

/-- Twisting a finite vector's inverse-scale automorphic form back to the canonical
Hilbert space recovers the original vector. -/
theorem automorphicScaleTwistToL2_inverseScaleForms (w : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀)) :
    D.automorphicScaleTwistToL2 C χ hD hG hχ (J.inverseScaleForms hD χ hχ w) = w.val := by
  apply Lp.ext
  refine (coeFn_canonicalContinuousToL2 hG _).trans ?_
  filter_upwards [J.ae_eq w] with q hrep
  have hq : LeftCosetSpace.mk (canonicalRationalSubgroup ℚ G) q.out = q := Quotient.out_eq q
  rw [hrep, show
    D.automorphicScaleTwistToCanonical C χ hD hG hχ (J.inverseScaleForms hD χ hχ w) q =
      D.automorphicScaleTwist C χ (J.inverseScaleForms hD χ hχ w)
        (D.adelicPointsContinuousEquiv q.out) from
    (congrArg (D.automorphicScaleTwistToCanonical C χ hD hG hχ
      (J.inverseScaleForms hD χ hχ w)) hq.symm).trans
      (D.automorphicScaleTwistToCanonical_mk C χ hD hG hχ _ _)]
  change (adelicScaleCharacter σ χ (D.adelicPointsContinuousEquiv q.out) : ℂ) *
    (J.inverseScaleForms hD χ hχ w).val.val (D.adelicPointsContinuousEquiv q.out) = _
  rw [inverseScaleForms_apply, ← mul_assoc, ← Units.val_mul]
  simp only [adelicScaleCharacter, MonoidHom.comp_apply, MonoidHom.inv_apply, mul_inv_cancel,
    Units.val_one, one_mul]

theorem inverseScaleForms_injective : Function.Injective (J.inverseScaleForms hD χ hχ) := by
  intro v w he
  apply Subtype.ext
  rw [← J.automorphicScaleTwistToL2_inverseScaleForms hD χ hχ v, he,
    J.automorphicScaleTwistToL2_inverseScaleForms hD χ hχ w]

section Lie

attribute [local instance 100] LieRing.ofAssociativeRing

omit [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)] in
/-- In the inverse-scale realization, transport of an untwisted Lie action adds
the differential of the inverse scale character. -/
theorem inverseScaleForms_lie {c : ℂ}
    (hc : ∀ t : ℝ, ((χ⁻¹ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
      (scalarCentral D.rationalInvolution (positiveRealScalarExp t).val) : ℂ) =
        Complex.exp (c * t))
    (X : D.complexLieAlgebra) (w y : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀))
    (hy : J.toForms y = D.automorphicLie C X (J.toForms w)) :
    D.automorphicLie C X (J.inverseScaleForms hD χ hχ w).val =
      (J.inverseScaleForms hD χ hχ (y + D.adelicScaleLieCharacter C c X • w)).val := by
  have hInv : Continuous (⇑(χ⁻¹)) := hχ.inv
  let T := D.automorphicAdelicScaleTwist C χ⁻¹ hInv
  change D.automorphicLie C X (T (J.toForms w)) =
    T (J.toForms (y + D.adelicScaleLieCharacter C c X • w))
  calc
    _ = T (D.automorphicLie C X (J.toForms w) +
        D.adelicScaleLieCharacter C c X • J.toForms w) :=
      D.automorphicLie_automorphicAdelicScaleTwist C χ⁻¹ hc hInv X (J.toForms w)
    _ = _ := congrArg T (by simp only [map_add, map_smul, hy])

end Lie

/-- The inverse-scale forms inherit the central character of the Hilbert summand
on the norm-one real centre. -/
theorem inverseScaleForms_centralNormOne
    (a : ↥(Subgroup.center (D.rationalInvolution.Points ℝ) ⊓ normOne D.rationalInvolution))
    (ha : ∀ x ∈ V,
      canonicalL2BoundedRightAction hG (D.adelicPointsContinuousEquiv.symm (a.val, 1)) x =
        ((χ (centreNormOneToCentre D a))⁻¹ : ℂˣ) • x)
    (w : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀)) :
    let k : D.archimedeanCentralizer C :=
      ⟨a.val, mem_archimedeanCentralizer_of_mem_center D C a.val a.property.1⟩
    D.automorphicCharacterKAction C z ε (D.positiveRealScalarStabilizer_commute C) k
      (J.inverseScaleForms hD χ hχ w) =
      ((χ (centreNormOneToCentre D a))⁻¹ : ℂˣ) • J.inverseScaleForms hD χ hχ w := by
  intro k
  apply D.automorphicScaleTwistToL2_injective C χ hD hG hχ
  change _ = D.automorphicScaleTwistToL2 C χ hD hG hχ
    ((((χ (centreNormOneToCentre D a))⁻¹ : ℂˣ) : ℂ) • J.inverseScaleForms hD χ hχ w)
  rw [map_smul, ← D.automorphicScaleTwistToL2_compact C χ hD hG hχ k a.property.2,
    J.automorphicScaleTwistToL2_inverseScaleForms hD χ hχ]
  have hchart : AdelicGroupPoints.ofInfinite ℚ G
      (D.infiniteAdelicPointsContinuousEquiv.symm k.val) =
      D.adelicPointsContinuousEquiv.symm (a.val, 1) := by
    apply D.adelicPointsContinuousEquiv.injective
    rw [D.adelicPointsContinuousEquiv_ofInfinite, ContinuousMulEquiv.apply_symm_apply,
      ContinuousMulEquiv.apply_symm_apply]
  rw [hchart]
  exact ha _ w.property.1

/-- On the twisted forms the finite Hilbert action is the automorphic finite action
times the finite scale character. -/
theorem inverseScaleForms_finite (g : FiniteAdelicGroupPoints ℚ G)
    (w : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀)) :
    ∃ y : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀),
      y.val = canonicalL2BoundedRightAction hG (AdelicGroupPoints.ofFinite ℚ G g) w.val ∧
      J.inverseScaleForms hD χ hχ y =
        (finiteScaleTwistCharacter σ χ (D.finiteAdelicPointsContinuousEquiv g) : ℂ) •
          D.automorphicCharacterFiniteAction C z ε (D.finiteAdelicPointsContinuousEquiv g)
            (J.inverseScaleForms hD χ hχ w) := by
  obtain ⟨y, hy, _⟩ := J.finiteTransport (D.finiteAdelicPointsContinuousEquiv g) w
  rw [ContinuousMulEquiv.symm_apply_apply] at hy
  refine ⟨y, hy, D.automorphicScaleTwistToL2_injective C χ hD hG hχ ?_⟩
  rw [map_smul, J.automorphicScaleTwistToL2_inverseScaleForms hD χ hχ, hy,
    ← D.automorphicScaleTwistToL2_finite C χ hD hG hχ,
    J.automorphicScaleTwistToL2_inverseScaleForms hD χ hχ]
  rfl

/-- The norm-one compact action on the finite vectors agrees with the action on
their inverse-scale automorphic forms. -/
theorem inverseScaleForms_compact (k : D.rationalInvolution.Points ℝ)
    (hk : k ∈ D.archimedeanCompact C) (hkn : k ∈ normOne σ)
    (w : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀)) :
    ∃ y : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀),
      y.val = canonicalL2BoundedRightAction hG (AdelicGroupPoints.ofInfinite ℚ G
        (D.infiniteAdelicPointsContinuousEquiv.symm k)) w.val ∧
      J.inverseScaleForms hD χ hχ y =
        D.automorphicCharacterKAction C z ε (D.positiveRealScalarStabilizer_commute C)
          ⟨k, hk.1⟩ (J.inverseScaleForms hD χ hχ w) := by
  obtain ⟨y, hy, _⟩ := J.compactTransport k hk w
  refine ⟨y, hy, D.automorphicScaleTwistToL2_injective C χ hD hG hχ ?_⟩
  rw [J.automorphicScaleTwistToL2_inverseScaleForms hD χ hχ, hy,
    ← D.automorphicScaleTwistToL2_compact C χ hD hG hχ ⟨k, hk.1⟩ hkn,
    J.automorphicScaleTwistToL2_inverseScaleForms hD χ hχ]
  rfl

end JointAutomorphicFormsRealization

end Langlands.Shimura.CentralSimpleUnitaryData
