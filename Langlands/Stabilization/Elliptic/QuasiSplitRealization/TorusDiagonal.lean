import Langlands.Stabilization.Elliptic.DualModel.Embeddings
import Langlands.GroupScheme.MatrixRepresentation.ParabolicOrbitWeightGap
import Langlands.GroupScheme.MatrixRepresentation.RationalDualConjugateIrreducibility

/-! # Torus coordinates in arbitrary representations of the pinned dual -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.LocalDuality
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open Langlands.Stabilization.Elliptic.DualModelConstruction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Elliptic.QuasiSplitRealization

section Diagonal

variable (D : BasedDatum.{0,0,0})

/-- Read a rational character of the pinned torus in the original cocharacter lattice. -/
def dualWeight (χ : rationalCharacters (Tk (X := D.Y) ℂ).toGrp) : D.Y :=
  (charEquiv ℂ).symm (rationalCharacters.equivCharacterLattice _ χ)

theorem dualWeight_eval (χ : rationalCharacters (Tk (X := D.Y) ℂ).toGrp) (κ : DualTorus D) :
    (rationalCharacterEval χ (dualTorusSections D κ) : ℂ) =
      (κ (Multiplicative.ofAdd (dualWeight D χ)) : ℂ) := by
  have h : charOf ℂ (dualWeight D χ) = rationalCharacters.equivCharacterLattice _ χ := by
    rw [← charEquiv_apply, dualWeight, AddEquiv.apply_symm_apply]
  rw [rationalCharacterEval_val, characterEval_apply,
    ← rationalCharacters.groupHom_equivCharacterLattice _ χ, ← h, gmPoints_charOf]
  simp only [dualTorusSections, MulEquiv.trans_apply]
  erw [MulEquiv.apply_symm_apply]
  exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.apply_symm_apply _

/-- In a single basis all dual torus elements act by evaluation on lattice elements. -/
theorem dualSection_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (ρ : MatrixRepresentation (complexDual D) n) :
    ∃ (p : GL n ℂ) (w : n → D.Y), ∀ κ : DualTorus D,
      (p * ρ.rationalMatrix (dualSection D κ) * p⁻¹).val =
        Matrix.diagonal (fun i => (κ (Multiplicative.ofAdd (w i)) : ℂ)) := by
  obtain ⟨q, χ, hχ⟩ := MatrixRepresentation.exists_hasTorusCharacterDiagonal ρ
    (T := Tk (X := D.Y) ℂ) (dualTorusInclusion D) (splitPinning (dualDatum D) ℂ).isSplitTorus
  refine ⟨(MatrixRepresentation.standard n (CommRingCat.of ℂ)).rationalMatrix q,
    fun i => dualWeight D (χ i), fun κ => ?_⟩
  rw [← MatrixRepresentation.conjugate_rationalMatrix]
  exact (hχ.rationalMatrix_eq_diagonal (dualTorusSections D κ)).trans
    (congrArg Matrix.diagonal (funext fun i => dualWeight_eval D (χ i) κ))

end Diagonal

variable {F : Type} [Field F] [NumberField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ a : Choice F H)

/-- The dual torus map before applying any matrix representation. -/
def pointEmbed : TorusDualPoints a →* rationalPoints (complexDual (baseDatum hH a₀)) :=
  (dualSection (baseDatum hH a₀)).comp (dualTransport hH a₀ a).toMonoidHom

theorem pointEmbed_injective : Function.Injective (pointEmbed hH a₀ a) :=
  (dualSection_injective _).comp (dualTransport hH a₀ a).injective

/-- Simultaneous diagonal coordinates for an arbitrary choice of geometric torus. -/
theorem pointEmbed_diagonal {n : ℕ}
    (ρ : MatrixRepresentation (complexDual (baseDatum hH a₀)) (Fin n)) :
    ∃ (p : ComplexGL n) (w : Fin n → a.lattice (AlgebraicClosure F)), ∀ z,
      (p * ρ.rationalMatrix (pointEmbed hH a₀ a z) * p⁻¹).val =
        Matrix.diagonal (fun i => (z (Multiplicative.ofAdd (w i)) : ℂ)) := by
  obtain ⟨p, w, hw⟩ := dualSection_diagonal (baseDatum hH a₀) ρ
  exact ⟨p, fun i => (transport hH a₀ a).equiv.coweightEquiv.symm (w i),
    fun z => hw (dualTransport hH a₀ a z)⟩

end Langlands.Stabilization.Elliptic.QuasiSplitRealization
