import Langlands.BaseChange.CyclicPrincipalSeriesIwahoriCoordinates
import Langlands.Representation.Induction.CharacterTwistProof
import Langlands.Representation.Smooth.FixedVectors.Definitions

/-!
# Unramified determinant twists on principal-series coordinates

Multiplication by the determinant character realizes a uniform change of the
inducing parameters on the actual induced functions. The resulting map acts
as the identity on the common compact evaluation coordinates.
-/

noncomputable section

open ValuativeRel Langlands.GeneralLinear Langlands.Induction
open Langlands.Conductor.UnramifiedPrincipalSeries
open Langlands.BushnellKutzko.SplitTypeJacquet

universe u

namespace Langlands.BaseChange.CyclicPrincipalSeriesDetTwist

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {ϖ : Fˣ}
  (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)

local notation "G" => GeneralLinear (m + 1) F
local notation "B" => upperTriangularSubgroup (m + 1) F
local notation "Z" => Fin (m + 1) → ℂˣ

/-- The unramified scalar character composed with the actual determinant. -/
def detCharacter (ζ : ℂˣ) : SmoothCharacter ℂ G where
  toMonoidHom := (character hϖ ζ).comp determinant
  isOpen_ker := (isOpen_ker_character hϖ ζ).preimage Matrix.GeneralLinearGroup.continuous_det

theorem detCharacter_eq_one_of_integral (ζ : ℂˣ) {g : G} (hg : g ∈ Kint F m) :
    (detCharacter (m := m) hϖ ζ).toMonoidHom g = 1 := by
  obtain ⟨k, rfl⟩ := hg
  change character hϖ ζ (Matrix.GeneralLinearGroup.det
    (Matrix.GeneralLinearGroup.map _ k)) = 1
  rw [Matrix.GeneralLinearGroup.map_det]
  exact character_unit hϖ ζ ((Valuation.integer.integers (valuation F)).valuation_unit
    (Matrix.GeneralLinearGroup.det k))

/-- Multiplying each inducing parameter by `ζ` twists the character of the
upper Borel by the restriction of the unramified determinant character. -/
theorem normalizedCharacter_scale {q : ℕ} (hq : IsResidueCardinality (F := F) q)
    (z : Z) (ζ : ℂˣ) :
    normalizedCharacter hϖ m hq (fun i => ζ * z i) =
      ((detCharacter (m := m) hϖ ζ).toMonoidHom.comp (Subgroup.subtype B)) *
        normalizedCharacter hϖ m hq z := by
  apply MonoidHom.ext
  intro b
  have hd : determinant b.val = ∏ i, diagonalUnit m i b := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, Units.coe_prod,
      Matrix.det_of_isUpperTriangular b.property]
    rfl
  simp only [normalizedCharacter, MonoidHom.mul_apply, inducingCharacter_apply, MonoidHom.comp_apply]
  change halfModulusCharacter hϖ m hq b * (∏ i, (ζ * z i) ^ ord hϖ (diagonalUnit m i b)) =
    character hϖ ζ (determinant b.val) *
      (halfModulusCharacter hϖ m hq b * (∏ i, z i ^ ord hϖ (diagonalUnit m i b)))
  rw [hd, map_prod, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [character_apply, mul_zpow]

private theorem exists_inductionTwistEquiv (η : SmoothCharacter ℂ G)
    (σ τ : Representation ℂ B ℂ) (h : twist (η.toMonoidHom.comp (Subgroup.subtype B)) σ = τ) :
    ∃ T : (twist η.toMonoidHom (smoothInduced B σ)).Equiv (smoothInduced B τ),
      ∀ f g, eval B τ (T f) g = (η.toMonoidHom g : ℂ) * eval B σ f g := by
  subst τ
  exact ⟨smoothInductionTwistEquiv B η σ, fun f g => smoothInductionTwistEquiv_eval B η σ f g⟩

/-- An actual equivalence from the determinant twist to the uniformly shifted
normalized principal series, given by multiplication on induced functions. -/
theorem exists_detTwistEquiv {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Z) (ζ : ℂˣ) :
    ∃ T : (twist (detCharacter (m := m) hϖ ζ).toMonoidHom (principalSeries hϖ m hq z)).Equiv
        (principalSeries hϖ m hq (fun i => ζ * z i)),
      ∀ f g, value hϖ m (T f) g =
        ((detCharacter (m := m) hϖ ζ).toMonoidHom g : ℂ) * value hϖ m f g := by
  apply exists_inductionTwistEquiv
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro x
  change (((detCharacter (m := m) hϖ ζ).toMonoidHom.comp (Subgroup.subtype B)) g : ℂ) *
      ((normalizedCharacter hϖ m hq z g : ℂ) * x) =
    (normalizedCharacter hϖ m hq (fun i => ζ * z i) g : ℂ) * x
  rw [normalizedCharacter_scale, MonoidHom.mul_apply, Units.val_mul, mul_assoc]

variable {π : 𝒪[F]} (hπ : Irreducible π)

local notation "I" => rotationParahoric hπ (BlockShape.singletons (m + 1))

/-- An Iwahori-fixed function remains fixed in its determinant twist. -/
def fixedTwistSource {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Z) (ζ : ℂˣ)
    (f : fixedVectors (principalSeries hϖ m hq z) (I).toSubgroup) :
    fixedVectors (twist (detCharacter (m := m) hϖ ζ).toMonoidHom (principalSeries hϖ m hq z))
      (I).toSubgroup :=
  ⟨f.val, fun k => by
    change ((detCharacter (m := m) hϖ ζ).toMonoidHom k.val : ℂ) •
      principalSeries hϖ m hq z k.val f.val = f.val
    rw [detCharacter_eq_one_of_integral hϖ ζ (J0_le_Kint _ k.property), Units.val_one, one_smul]
    exact f.property k⟩

open CyclicPrincipalSeriesIwahoriCoordinates in
/-- The twist map on actual fixed vectors preserves evaluation at every
inverse permutation representative. -/
theorem normalizedEvaluateEquiv_detTwist {q : ℕ} (hq : IsResidueCardinality (F := F) q)
    (z : Z) (ζ : ℂˣ)
    (T : (twist (detCharacter (m := m) hϖ ζ).toMonoidHom (principalSeries hϖ m hq z)).Equiv
      (principalSeries hϖ m hq (fun i => ζ * z i)))
    (hT : ∀ f g, value hϖ m (T f) g =
      ((detCharacter (m := m) hϖ ζ).toMonoidHom g : ℂ) * value hϖ m f g)
    (f : fixedVectors (principalSeries hϖ m hq z) (I).toSubgroup) :
    normalizedEvaluateEquiv hπ hϖ hq (fun i => ζ * z i)
        (fixedVectorsEquiv T (I).toSubgroup (fixedTwistSource hϖ hπ hq z ζ f)) =
      normalizedEvaluateEquiv hπ hϖ hq z f := by
  funext w
  change value hϖ m (T f.val) (permutation (m + 1) F w⁻¹) =
    value hϖ m f.val (permutation (m + 1) F w⁻¹)
  rw [hT, detCharacter_eq_one_of_integral hϖ ζ (AffineGeneric.permutation_mem_integralSubgroup _),
    Units.val_one, one_mul]

end Langlands.BaseChange.CyclicPrincipalSeriesDetTwist

namespace Langlands.BaseChange

open CyclicPrincipalSeriesDetTwist CyclicPrincipalSeriesIwahoriCoordinates

/-- Uniform parameter scaling is implemented by the unramified determinant
twist, with identity action in the Iwahori evaluation coordinates. -/
def CyclicPrincipalSeriesDetTwistStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (m : ℕ) {π : 𝒪[F]} (hπ : Irreducible π)
    {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ) (ζ : ℂˣ),
    let I := (rotationParahoric hπ (BlockShape.singletons (m + 1))).toSubgroup
    let η := (detCharacter (m := m) hϖ ζ).toMonoidHom
    ∃ T : (twist η (principalSeries hϖ m hq z)).Equiv
        (principalSeries hϖ m hq (fun i => ζ * z i)),
      (∀ f g, value hϖ m (T f) g = (η g : ℂ) * value hϖ m f g) ∧
      ∀ f, normalizedEvaluateEquiv hπ hϖ hq (fun i => ζ * z i)
          (fixedVectorsEquiv T I (fixedTwistSource hϖ hπ hq z ζ f)) =
        normalizedEvaluateEquiv hπ hϖ hq z f

theorem cyclicPrincipalSeriesDetTwist : CyclicPrincipalSeriesDetTwistStatement.{u} := by
  intro F _ _ _ _ m π hπ ϖ hϖ q hq z ζ
  obtain ⟨T, hT⟩ := exists_detTwistEquiv hϖ hq z ζ
  exact ⟨T, hT, normalizedEvaluateEquiv_detTwist hϖ hπ hq z ζ T hT⟩

end Langlands.BaseChange
