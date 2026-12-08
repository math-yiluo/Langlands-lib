import Langlands.BaseChange.CyclicPrincipalSeriesIwahoriCoordinates
import Langlands.Group.GL.ComplexSphericalPrincipalSeries
import Langlands.Representation.Hecke.ActionProjection

/-!
# Iwahori rotation on principal-series coordinates

The rotation acts on inverse Weyl coordinates by a cyclic permutation of the
argument and the Borel character of a diagonal uniformizer in one position.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Induction
open Langlands.BushnellKutzko Langlands.Hecke Langlands.Conductor.UnramifiedPrincipalSeries

namespace Langlands.BaseChange.CyclicPrincipalSeriesRotation

open CyclicPrincipalSeriesIwahoriCoordinates

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)

local notation "G" => GeneralLinear (m + 1) F
local notation "B" => upperTriangularSubgroup (m + 1) F
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "P" => GeneralLinear.permutation (m + 1) F
local notation "ιShape" => BlockShape.singletons (m + 1)
local notation "I" => rotationParahoric hπ ιShape

/-- The unit of the field given by the uniformizer of the rotation. -/
def rotationUniformizer : Fˣ := Units.mk0 (π : F) (coe_uniformizer_ne_zero hπ)

/-- The diagonal uniformizer at coordinate `r`, regarded as a Borel element. -/
def rotationTorus (r : Fin (m + 1)) : B :=
  torusBorel m (rotationUniformizer hπ) (Pi.single r 1)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem iwahoriRotation_eq_torus_permutation :
    iwahoriRotation hπ m =
      (rotationTorus hπ (Fin.last m)).val * P ((finRotate (m + 1))⁻¹) := by
  apply Units.ext
  rw [IwahoriSliceTrace.coe_iwahoriRotation_eq, Units.val_mul, permutation_coe, inv_inv]
  congr 1
  change Matrix.diagonal (rotationWeight m π) =
    Matrix.diagonal (fun r => (((rotationUniformizer hπ) ^ (Pi.single (Fin.last m) 1) r : Fˣ) : F))
  congr 1
  funext r
  by_cases hr : r = Fin.last m
  · subst r
    simp only [rotationWeight, ite_true, Pi.single_eq_same, zpow_one, rotationUniformizer,
      Units.val_mk0]
  · simp only [rotationWeight, ite_eq_right hr, Pi.single_eq_of_ne hr, zpow_zero, Units.val_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Move the rotation's diagonal factor through the inverse permutation matrix. -/
theorem permutation_inv_mul_iwahoriRotation (w : W) :
    P w⁻¹ * iwahoriRotation hπ m =
      (rotationTorus hπ (w⁻¹ (Fin.last m))).val * P ((finRotate (m + 1) * w)⁻¹) := by
  rw [iwahoriRotation_eq_torus_permutation hπ, ← mul_assoc, mul_inv_rev, map_mul, ← mul_assoc]
  change P w⁻¹ * Iwasawa.diagonalUnits
      (fun r => rotationUniformizer hπ ^ (Pi.single (Fin.last m) 1 : Fin (m + 1) → ℤ) r) *
        P ((finRotate (m + 1))⁻¹) =
    Iwasawa.diagonalUnits
      (fun r => rotationUniformizer hπ ^ (Pi.single (w⁻¹ (Fin.last m)) 1 : Fin (m + 1) → ℤ) r) *
        P w⁻¹ * P ((finRotate (m + 1))⁻¹)
  rw [permutation_mul_diagonalUnits]
  congr 3
  funext r
  simp only [inv_inv, Pi.single_apply, Equiv.Perm.coe_inv, Equiv.eq_symm_apply]

variable [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
  (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure]

/-- The test of the basic rotation coset acts through a weighted cyclic
permutation in the actual inverse Weyl coordinates. -/
theorem evaluate_normalizedRotationTest (χ : B →* ℂˣ)
    (f : fixedVectors (smoothInduced B (characterRepresentation χ)) (I).toSubgroup) (w : W) :
    eval B (characterRepresentation χ)
      (integratedAction μ (smoothInduced B (characterRepresentation χ))
        (smoothInduced_smooth B (characterRepresentation χ))
        (normalizedRotationTest hπ ιShape μ 1) f.val) (P w⁻¹) =
      (χ (rotationTorus hπ (w⁻¹ (Fin.last m))) : ℂ) * evaluate hπ χ f (finRotate (m + 1) * w) := by
  let σ := characterRepresentation χ
  let ρ := smoothInduced B σ
  let hρ := smoothInduced_smooth B σ
  let hI := isCompact_rotationParahoric hπ ιShape
  have he : integratedAction μ ρ hρ (normalizedRotationTest hπ ιShape μ 1) f.val =
      ρ (iwahoriRotation hπ m) f.val := by
    unfold normalizedRotationTest
    rw [zpow_one, integratedAction_leftTranslate]
    change ρ (iwahoriRotation hπ m)
      (heckeAction μ ρ hρ (HeckeAlgebra.normalizedIndicator μ I hI) f.val) = _
    rw [heckeAction_normalizedIndicator_of_fixed μ ρ hρ I hI f.property]
  rw [he]
  change eval B σ f.val (P w⁻¹ * iwahoriRotation hπ m) = _
  rw [permutation_inv_mul_iwahoriRotation hπ, eval_covariant]
  rfl

omit [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
  [μ.IsHaarMeasure] in
/-- The rotation coefficient for the normalized unramified principal series. -/
theorem normalizedCharacter_rotationTorus
    (hϖ : Iwasawa.IsUniformizingElement (valuation F) (rotationUniformizer hπ))
    {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ) (r : Fin (m + 1)) :
    (normalizedCharacter hϖ m hq z (rotationTorus hπ r) : ℂ) =
      ((Real.sqrt (q : ℝ) : ℝ) : ℂ) ^ (2 * (r.val : ℤ) - (m : ℤ)) * (z r : ℂ) := by
  let e : Fin (m + 1) → ℤ := Pi.single r 1
  have hsum : (∑ k : Fin (m + 1), ((m : ℤ) - 2 * (k : ℤ)) * e k) =
      (m : ℤ) - 2 * (r : ℤ) := by
    rw [Finset.sum_eq_single r]
    · simp [e]
    · intro k _ hk
      simp [e, hk]
    · simp
  have hprod : ∏ k, z k ^ e k = z r := by
    rw [Finset.prod_eq_single r]
    · simp [e]
    · intro k _ hk
      simp [e, hk]
    · simp
  have he := ComplexSpherical.principalSeriesExponentCharacter_apply hϖ hq z e
  change normalizedCharacter hϖ m hq z (rotationTorus hπ r) =
    sqrtResidueUnit hq ^ (-(∑ k : Fin (m + 1), ((m : ℤ) - 2 * (k : ℤ)) * e k)) *
      ∏ k, z k ^ e k at he
  rw [he, hsum, hprod, Units.val_mul, Units.val_zpow_eq_zpow_val, sqrtResidueUnit_val,
    neg_sub]

/-- Explicit rotation action for normalized Satake parameters. -/
theorem value_normalizedPrincipalSeriesRotationTest
    (hϖ : Iwasawa.IsUniformizingElement (valuation F) (rotationUniformizer hπ))
    {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ)
    (f : fixedVectors (principalSeries hϖ m hq z) (I).toSubgroup) (w : W) :
    let r := w⁻¹ (Fin.last m)
    value hϖ m
      (integratedAction μ (principalSeries hϖ m hq z) (principalSeries_smooth hϖ m hq z)
        (normalizedRotationTest hπ ιShape μ 1) f.val) (P w⁻¹) =
      (((Real.sqrt (q : ℝ) : ℝ) : ℂ) ^ (2 * (r.val : ℤ) - (m : ℤ)) * (z r : ℂ)) *
        normalizedEvaluateEquiv hπ hϖ hq z f (finRotate (m + 1) * w) := by
  let χ := normalizedCharacter hϖ m hq z
  change eval B (characterRepresentation χ)
    (integratedAction μ (smoothInduced B (characterRepresentation χ))
      (smoothInduced_smooth B (characterRepresentation χ))
      (normalizedRotationTest hπ ιShape μ 1) f.val) (P w⁻¹) = _
  rw [evaluate_normalizedRotationTest hπ μ χ f w,
    normalizedCharacter_rotationTorus hπ hϖ hq z]
  rfl

end Langlands.BaseChange.CyclicPrincipalSeriesRotation

namespace Langlands.BaseChange

open CyclicPrincipalSeriesIwahoriCoordinates CyclicPrincipalSeriesRotation

universe u

/-- In the actual normalized principal series, the basic rotation test is
a weighted cyclic shift of inverse Weyl coordinates. -/
def CyclicPrincipalSeriesRotationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) {π : 𝒪[F]} (hπ : Irreducible π),
    let G := GeneralLinear (m + 1) F
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      (hϖ : Iwasawa.IsUniformizingElement (valuation F) (rotationUniformizer hπ))
      {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ),
    let I := rotationParahoric hπ (BlockShape.singletons (m + 1))
    ∀ (f : fixedVectors (principalSeries hϖ m hq z) I.toSubgroup) (w : Equiv.Perm (Fin (m + 1))),
    let r := w⁻¹ (Fin.last m)
    value hϖ m
      (integratedAction μ (principalSeries hϖ m hq z) (principalSeries_smooth hϖ m hq z)
        (normalizedRotationTest hπ (BlockShape.singletons (m + 1)) μ 1) f.val)
      (GeneralLinear.permutation (m + 1) F w⁻¹) =
      (((Real.sqrt (q : ℝ) : ℝ) : ℂ) ^ (2 * (r.val : ℤ) - (m : ℤ)) * (z r : ℂ)) *
        normalizedEvaluateEquiv hπ hϖ hq z f (finRotate (m + 1) * w)

theorem cyclicPrincipalSeriesRotation : CyclicPrincipalSeriesRotationStatement := by
  intro F _ _ _ _ m π hπ G _ _ μ _ hϖ q hq z I f w
  exact value_normalizedPrincipalSeriesRotationTest hπ μ hϖ hq z f w

end Langlands.BaseChange
