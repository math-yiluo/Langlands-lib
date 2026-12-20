import Langlands.Endoscopy.Classical.ReflectionSquare
import Langlands.Endoscopy.Classical.ReflectionAsai

/-! # Pure grades in the Artin convention -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection
open Matrix Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure
open NonabelianSystem.DeligneHenniart

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {k d : ℕ}

section Coordinates
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (φ : LRep nonarchimedean (weilSubgroup F E) d) (e : V ≃ₗ[ℂ] (Fin d → ℂ))

/-- Pull the dual of the geometric pair back to the dual of the matrix model. -/
def factorCoords : (artinFactorPair.{u,v} F E φ) ≃ₗ[ℂ] Module.Dual ℂ V :=
  (e.trans (ULift.moduleEquiv : ULift.{max u v} (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)).symm).dualMap

theorem factorCoords_weil (a : weilSubgroup F E) (ℓ : artinFactorPair.{u,v} F E φ)
    (Z Y : V) (hY : e Y = (φ.val (a⁻¹,(geometricNorm F E).diagonal a⁻¹)).val *ᵥ e Z) :
    factorCoords φ e ((artinFactorPair.{u,v} F E φ).representation a ℓ) Z =
      factorCoords φ e ℓ Y := by
  let f : Module.Dual ℂ (ULift.{max u v} (Fin d → ℂ)) := ℓ
  change f (ULift.up ((φ.val (a⁻¹,(geometricNorm F E).diagonal a⁻¹)).val *ᵥ e Z)) =
    f (ULift.up (e Y))
  rw [hY]

theorem factorCoords_monodromy (ℓ : artinFactorPair.{u,v} F E φ) (Z Y : V)
    (hY : e Y = deligneMonodromy φ *ᵥ e Z) :
    factorCoords φ e ((artinFactorPair.{u,v} F E φ).monodromy ℓ) Z =
      -factorCoords φ e ℓ Y := by
  let f : Module.Dual ℂ (ULift.{max u v} (Fin d → ℂ)) := ℓ
  change -f (ULift.up (deligneMonodromy φ *ᵥ e Z)) = -f (ULift.up (e Y))
  rw [hY]

end Coordinates

/-- The infinitesimal congruence action preserves either signed square. -/
def squareDerivative (N : Sq (Fin k)) {δ : ℂ} (Z : square (Fin k) δ) : square (Fin k) δ :=
  ⟨N * Z.val + Z.val * Nᵀ, by
    have hz : Z.valᵀ = δ • Z.val := Z.property
    change (_ + _)ᵀ = δ • (_ + _)
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hz, Matrix.mul_smul,
      Matrix.smul_mul, add_comm, smul_add]⟩

theorem squareDerivative_coords {W : Type*} [Group W] [TopologicalSpace W]
    (φ : LRep nonarchimedean W k) {δ : ℂ} (Z : square (Fin k) δ) :
    squareCoords k δ (squareDerivative (deligneMonodromy φ) Z) =
      deligneMonodromy (squareL δ φ) *ᵥ squareCoords k δ Z := by
  have hj : Function.Injective (squareInclusion k δ) :=
    (flatten k k).injective.comp (Subtype.val_injective.comp (squareCoords k δ).symm.injective)
  apply hj
  rw [squareInclusion_apply, squareL_monodromy]
  rfl

namespace Tower
section Square
variable (δ : ℂ) (A : ARep nonarchimedean (base F) k)

/-- Coordinates for the pure Artin factor of a signed square. -/
def squareArtinCoords :
    (artinFactorPair.{u,v} F (baseExtension F) (squareL δ (associatedArtinRep A))) ≃ₗ[ℂ]
      Module.Dual ℂ (square (Fin k) δ) :=
  factorCoords (squareL δ (associatedArtinRep A)) (squareCoords k δ)

theorem squareArtinCoords_weil (a : base F)
    (ℓ : artinFactorPair.{u,v} F (baseExtension F) (squareL δ (associatedArtinRep A)))
    (Z : square (Fin k) δ) :
    squareArtinCoords δ A ((artinFactorPair.{u,v} F (baseExtension F)
      (squareL δ (associatedArtinRep A))).representation a ℓ) Z =
    squareArtinCoords δ A ℓ (congrSquare (A.val ((a⁻¹,(geometricNorm F (baseExtension F)).diagonal a⁻¹),
      (artinNorm F (baseExtension F)).diagonal a⁻¹)).val Z) :=
  factorCoords_weil _ (squareCoords k δ) a ℓ Z _ (squareL_act δ (associatedArtinRep A) _ Z)

theorem squareArtinCoords_monodromy
    (ℓ : artinFactorPair.{u,v} F (baseExtension F) (squareL δ (associatedArtinRep A)))
    (Z : square (Fin k) δ) :
    squareArtinCoords δ A ((artinFactorPair.{u,v} F (baseExtension F)
      (squareL δ (associatedArtinRep A))).monodromy ℓ) Z =
    -squareArtinCoords δ A ℓ (squareDerivative (deligneMonodromy (associatedArtinRep A)) Z) :=
  factorCoords_monodromy _ (squareCoords k δ) ℓ Z _ (squareDerivative_coords (associatedArtinRep A) Z)

end Square

section Asai
variable (n : ℕ) (h : Module.finrank F.Carrier E.field = 2) (w : base F) (hw : w ∉ sub F E)
  (A : ARep nonarchimedean (weilSubgroup F E) k)

/-- Coordinates for the pure Artin factor of the unitary reflection. -/
def asaiArtinCoords :
    (artinFactorPair.{u,v} F (baseExtension F) (asaiL n h w hw (associatedArtinRep A))) ≃ₗ[ℂ]
      Module.Dual ℂ (Sq (Fin k)) :=
  factorCoords (asaiL n h w hw (associatedArtinRep A)) (flatten k k)

theorem asaiArtinCoords_weil (a : base F)
    (ℓ : artinFactorPair.{u,v} F (baseExtension F) (asaiL n h w hw (associatedArtinRep A)))
    (Z : Sq (Fin k)) :
    asaiArtinCoords n h w hw A ((artinFactorPair.{u,v} F (baseExtension F)
      (asaiL n h w hw (associatedArtinRep A))).representation a ℓ) Z =
    asaiArtinCoords n h w hw A ℓ (Unitary.asai ((index_langlands F E).trans h) (w,1) hw
      (-(Unitary.pinned n).ε) ((associatedArtinRep A).val.comp (project F E))
      (a⁻¹,(geometricNorm F (baseExtension F)).diagonal a⁻¹) Z) :=
  factorCoords_weil _ (flatten k k) a ℓ Z _ (asaiL_act n h w hw (associatedArtinRep A) _ Z)

theorem asaiArtinCoords_monodromy
    (ℓ : artinFactorPair.{u,v} F (baseExtension F) (asaiL n h w hw (associatedArtinRep A)))
    (Z : Sq (Fin k)) :
    asaiArtinCoords n h w hw A ((artinFactorPair.{u,v} F (baseExtension F)
      (asaiL n h w hw (associatedArtinRep A))).monodromy ℓ) Z =
    -asaiArtinCoords n h w hw A ℓ (deligneMonodromy (associatedArtinRep A) * Z +
      Z * (deligneMonodromy (associatedArtinRep A))ᵀ) :=
  factorCoords_monodromy _ (flatten k k) ℓ Z _ (asaiL_monodromy n h w hw (associatedArtinRep A) Z)

end Asai
end Tower
end Langlands.Endoscopy.ClassicalReflection
