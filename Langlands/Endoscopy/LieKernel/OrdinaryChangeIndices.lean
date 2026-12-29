import Langlands.Endoscopy.LieKernel.WeilProof
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof
import Langlands.Endoscopy.LieKernel.OrdinaryChangeProducts

/-! # Cartan Weil indices in an ordinary diagram -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G S : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom]
  {ψ : UnitaryAdditiveCharacter F}

def cartanIndex (P : Kernel G ψ) (x : Space G) : ℂ :=
  Theta.weilIndex (fun v : Cartan G x =>
    ψ.complex (P.pairing.form.restrict (Cartan G x) v v / 2))

set_option maxHeartbeats 900000 in
theorem cartanIndex_eq {P : Kernel G ψ} {R : Kernel S ψ} {x : Space G} {z : Space S}
    {e : Cartan G x ≃ₗ[F] Cartan S z} (h : CompatibleAt P R x z e) :
    cartanIndex R z = cartanIndex P x := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsModuleTopology F (Space S) := ⟨rfl⟩
  obtain ⟨he, _, hz, _⟩ := h
  have hR : (R.pairing.form.restrict (Cartan S z)).IsSymm :=
    ⟨fun v w => R.pairing.symmetric.eq v.val w.val⟩
  unfold cartanIndex
  refine WeilProof.weilIndex_halfPhase_linearEquiv (V := Cartan G x) (W := Cartan S z)
    ψ ψ (P.pairing.form.restrict (Cartan G x)) hR
    (OrbitMeasuresProof.restrict_nondegenerate R.pairing hz) e ?_
  intro v
  exact congrArg (fun r : F => ψ.complex (r / 2)) (he v v)

theorem gamma_ne_zero (P : Kernel G ψ) : P.gamma ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [(weil G ψ P).2.2.1]; exact one_ne_zero)

/-- Cancel the common Cartan indices after dividing the two change formulae. -/
theorem ratio_of_common_indices {g g' h h' r r' : ℂ} {s t q : ℂˣ}
    (hg : g ≠ 0) (hh' : h' ≠ 0) (hr : ‖r‖ = 1)
    (hgs : g' * r = g * r' * (s : ℂ)) (hht : h' * r = h * r' * (t : ℂ))
    (he : q * t = s) : (q : ℂ) = g' * h / (g * h') := by
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; exact one_ne_zero)
  rw [eq_div_iff (mul_ne_zero hg hh')]
  apply mul_right_cancel₀ hr0
  rw [← he, Units.val_mul] at hgs
  calc
    _ = (q : ℂ) * g * (h' * r) := by ring
    _ = g' * r * h := by rw [hht, hgs]; ring
    _ = _ := by ring

end Langlands.Endoscopy.LieKernel
