import Langlands.Global.SimilitudeNormMultiplierHom

/-! # The common multiplier character of the norm-multiplier group scheme -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.CentralSimple Langlands.GroupScheme Langlands.ReducedNorm Langlands.Shimura
open Langlands.GroupScheme.SU3Root (conjugation)
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.CentralSimple.UnitaryPoints

variable (k F E : Type u) [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
  [FiniteDimensional k F] [FiniteDimensional F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

local notation "Base" => Spec (CommRingCat.of k)
local notation "D" => restrictedNormMultiplierGroupScheme k F E

private abbrev sections (T : Over Base) : CommAlgCat (CommRingCat.of k) :=
  ((algΓ (CommRingCat.of k)).obj T).unop

private def multiplierPoint (n : ℕ) (T : Over Base) :
    (T ⟶ (D n).X) →* (T ⟶ (Gm Base).X) :=
  (Gm.pointsEquiv Base T).symm.toMonoidHom.comp
    ((MonoidHom.snd _ _).comp
      ((restrictedNormMultiplierTarget k F E (sections k T) n).subtype.comp
        (restrictedNormMultiplierPointsEquiv k F E n T).toMonoidHom))

private theorem multiplierPoint_naturality (n : ℕ) {T T' : Over Base} (a : T' ⟶ T)
    (x : T ⟶ (D n).X) :
    multiplierPoint k F E n T' (a ≫ x) = a ≫ multiplierPoint k F E n T x := by
  apply (Gm.pointsEquiv Base T').injective
  rw [Gm.pointsEquiv_naturality]
  simp only [multiplierPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  rfl

/-- The multiplier projection from the norm-multiplier group scheme to `Gm`. -/
def restrictedNormMultiplierCharacter (n : ℕ) : (D n) ⟶ (Gm Base).toGrp :=
  homOfPoints (multiplierPoint k F E n) (multiplierPoint_naturality k F E n)

/-- The character evaluates to the second coordinate of each norm-multiplier pair. -/
theorem restrictedNormMultiplierCharacter_points (n : ℕ) (T : Over Base)
    (x : T ⟶ (D n).X) :
    Gm.pointsEquiv Base T (x ≫ (restrictedNormMultiplierCharacter k F E n).hom.hom) =
      (restrictedNormMultiplierPointsEquiv k F E n T x).1.2 := by
  rw [restrictedNormMultiplierCharacter, comp_homOfPoints]
  change Gm.pointsEquiv Base T ((Gm.pointsEquiv Base T).symm
    (restrictedNormMultiplierPointsEquiv k F E n T x).1.2) = _
  rw [MulEquiv.apply_symm_apply]

variable {k F E}
variable {B : Type u} [Ring B] [Algebra k B] [Algebra F B] [Algebra E B]
  [IsScalarTower k F B] [IsScalarTower F E B] [FiniteDimensional E B]
  [Algebra.IsCentral E B] [IsSimpleRing B]
  {κ : Type u} [Fintype κ] (b : Module.Basis κ k B)
  (σ : AlgebraInvolution k B) (τ : AlgebraInvolution F B)
  (h : ∀ a : B, σ a = τ a)
  (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a))

/-- Pulling back the common character gives the original similitude multiplier. -/
theorem restrictedNormMultiplierHom_comp_character :
    restrictedNormMultiplierHom b σ τ h hτ ≫
      restrictedNormMultiplierCharacter k F E (reducedDegree E B) =
      AlgebraInvolution.SchemeModel.multiplier b σ := by
  apply hom_ext_points
  intro T x
  apply (Gm.pointsEquiv Base T).injective
  change Gm.pointsEquiv Base T
      (x ≫ (restrictedNormMultiplierHom b σ τ h hτ).hom.hom ≫
        (restrictedNormMultiplierCharacter k F E (reducedDegree E B)).hom.hom) = _
  rw [← Category.assoc, restrictedNormMultiplierCharacter_points,
    restrictedNormMultiplierHom_points, AlgebraInvolution.SchemeModel.multiplier_points]
  rfl

end Langlands.CentralSimple.UnitaryPoints

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple.UnitaryPoints
open scoped Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
  {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)

/-- The multiplier character on the rational torus common to both similitude groups. -/
def rationalNormMultiplierCharacter :
    σ.rationalNormMultiplierGroupScheme hσ ⟶ (Gm (Spec (CommRingCat.of ℚ))).toGrp := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact restrictedNormMultiplierCharacter ℚ σ.rationalFixedCenter (RationalCenter B)
    (reducedDegree (RationalCenter B) B)

theorem rationalNormMultiplierHom_comp_character :
    σ.rationalNormMultiplierHom b hσ ≫ σ.rationalNormMultiplierCharacter hσ =
      SchemeModel.multiplier b σ := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact restrictedNormMultiplierHom_comp_character
    (F := σ.rationalFixedCenter) (E := RationalCenter B) b σ σ.overRationalFixedCenter
    (fun _ => rfl) (σ.apply_center_eq_conjugation hσ)

theorem rationalTwistNormMultiplierHom_comp_character (a : Bˣ) (ha : σ (a : B) = a) :
    σ.rationalTwistNormMultiplierHom b hσ a ha ≫ σ.rationalNormMultiplierCharacter hσ =
      SchemeModel.multiplier b (σ.hermitianTwist a ha) := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact restrictedNormMultiplierHom_comp_character
    (F := σ.rationalFixedCenter) (E := RationalCenter B) b (σ.hermitianTwist a ha)
    (σ.overRationalFixedCenter.adjoint a ha) (fun _ => rfl)
    (adjoint_apply_center _ _ _ (σ.apply_center_eq_conjugation hσ))

end Langlands.Shimura.AlgebraInvolution
