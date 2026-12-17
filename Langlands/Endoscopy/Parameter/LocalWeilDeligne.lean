import Langlands.Endoscopy.Parameter.WeilDelignePair
import Langlands.Endoscopy.Parameter.PadicNorm
import Langlands.Endoscopy.Parameter.AssociatedLProof
import Langlands.Weil.Local.ContinuityProof
import Langlands.Correspondence.Domains

/-! # From local general linear parameters to geometric Weil–Deligne classes -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Weil.Local LocalKind Correspondence

universe u v

/-- The diagonal restriction has semisimple values for every Weil element. -/
theorem wdWeil_semisimple {W : Type u} [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] {N : ℕ} (ν : WeilNorm W) (φ : LRep nonarchimedean W N) :
    SemisimpleOnWeil (wdWeil ν φ) := by
  let ψ : AHom archimedean W N := φ.val
  have h : IsRepresentation ψ := by
    refine ⟨φ.property.1, φ.property.2.1, ?_⟩
    intro i j
    obtain ⟨P,hP⟩ := φ.property.2.2 i j
    refine ⟨MvPolynomial.rename (fun x => (true, x)) P, fun d a => ?_⟩
    rw [MvPolynomial.eval_rename]
    exact hP a
  exact (isL_associatedHom ν h).1

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- The positive geometric norm on the full local Weil group. -/
def localGeometricNorm : WeilNorm (localWeilGroup F) where
  norm := { toFun := fun w => (padicNorm F).norm w⁻¹
            map_one' := by simp
            map_mul' := by intro w t; simp [mul_comm]
            continuous_toFun := (padicNorm F).norm.continuous.comp continuous_inv }
  positive w := (padicNorm F).positive w⁻¹

theorem localGeometricNorm_spec (w : localWeilGroup F) :
    ((localNormCharacter F).toMonoidHom w : ℂ) = ((localGeometricNorm F).norm w : ℂ) := by
  change (localNormCharacter F w : ℂ) = ((padicNorm F).norm w⁻¹ : ℂ)
  rw [padicNorm_complex, map_inv, Units.val_inv_eq_inv_val, inv_inv]

variable {N : ℕ} (φ : LRep nonarchimedean (localWeilGroup F) N)

/-- The geometric pair in coordinates in the specified carrier universe. -/
def localWDPair : LocalWeilDeligneRepresentation.{u,v} F :=
  wdPair (localGeometricNorm F) φ (wdCoordinates.{v} N) (localNormCharacter F).toMonoidHom
    (localGeometricNorm_spec F)

theorem localWDPair_rank : (localWDPair.{u,v} F φ).rank = N := by
  change Module.finrank ℂ (ULift.{v} (Fin N → ℂ)) = N
  rw [ULift.moduleEquiv.finrank_eq]
  simp

theorem localWDPair_parameter :
    IsLocalFrobeniusSemisimpleParameter F (localWDPair.{u,v} F φ) := by
  constructor
  · apply (localWeilContinuity F (localWDPair.{u,v} F φ).toFiniteRepresentation).2.2.1.mp
    exact wdPair_continuous _ _ _ _ _
  · intro w _
    let f := Matrix.toLin' (wdWeil (localGeometricNorm F) φ w).val
    have hs : Module.End.IsSemisimple f := wdWeil_semisimple (localGeometricNorm F) φ w
    let e : (Fin N → ℂ) ≃ₗ[ℂ] ULift.{v} (Fin N → ℂ) := ULift.moduleEquiv.symm
    change Module.End.IsSemisimple (LinearEquiv.conjAlgEquiv ℂ e f)
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hs.minpoly_squarefree
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

/-- The coordinate map, including the parameter conditions and rank. -/
def localWDClass (n : ℕ+) : LClass nonarchimedean (localWeilGroup F) n →
    WeilDeligneClass.{u,v} F n :=
  Quotient.lift (fun φ => ⟨Quotient.mk _ ⟨localWDPair F φ, localWDPair_parameter F φ⟩,
    localWDPair_rank F φ⟩) (by
      rintro φ ψ ⟨g,hg⟩
      apply Subtype.ext
      exact Quotient.sound ⟨wdPairEquiv (localGeometricNorm F) φ (wdCoordinates.{v} n)
        (localNormCharacter F).toMonoidHom (localGeometricNorm_spec F) ψ g hg⟩)

theorem parameterForget_localWDClass (n : ℕ+) (c : LClass nonarchimedean (localWeilGroup F) n) :
    parameterForget F (localWDClass.{u,v} F n c) =
      wdClass (localGeometricNorm F) (localNormCharacter F).toMonoidHom (wdCoordinates.{v} n)
        (localGeometricNorm_spec F) c := by
  induction c using Quotient.inductionOn
  rfl

/-- Bijectivity of the specific geometric coordinate map at all positive ranks. -/
def LocalWDClassStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (n : ℕ+),
    Function.Bijective (localWDClass.{u,v} F n)

end Langlands.Endoscopy.Parameter
