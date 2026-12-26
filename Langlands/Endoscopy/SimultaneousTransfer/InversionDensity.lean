import Langlands.Endoscopy.SimultaneousTransfer.InversionTwist
import Langlands.GroupScheme.Lie.SplitTorusCoordinates
import Langlands.Representation.Hecke.TestFunction

noncomputable section
open MeasureTheory
namespace Langlands.Endoscopy.SimultaneousTransfer.Inversion
open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 60000

variable {F : Type} [Field F]

theorem differential (p : rationalPoints (torus F)) :
    adjointDifferential (twist F) p = -LinearMap.id := by
  unfold adjointDifferential
  rw [adjoint_eq]
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  apply Subtype.ext
  exact comp_inverseMap F x.toMul.val

theorem dimension (F : Type) [Field F] : Module.finrank F (Additive (lieKernel (torus F) F)) = 1 := by
  rw [IsSplitTorus.finrank_lieKernel_eq_cocharacter isSplitTorus_gm]
  exact (gmEndEquiv F).toIntLinearEquiv.finrank_eq.trans (Module.finrank_self ℤ)

private theorem determinant {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [CharZero F] (h : Module.finrank F V = 1) :
    movingDet (-LinearMap.id : Module.End F V) = 2 := by
  let b : Module.End F V := LinearMap.id - (-LinearMap.id)
  let K := LinearMap.ker b
  have hb (x : V) : b x = (2 : F) • x := by simp [b, two_smul]
  have hk : K = ⊥ := by
    ext x
    change b x = 0 ↔ x = 0
    rw [hb, smul_eq_zero, or_iff_right (two_ne_zero : (2 : F) ≠ 0)]
  have hd := K.finrank_quotient_add_finrank
  have hq : Module.finrank F (V ⧸ K) = 1 := by
    rw [hk, finrank_bot, add_zero, h] at hd
    rw [hk]
    exact hd
  have he (le : K ≤ K.comap b) : K.mapQ K b le = (2 : F) • LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := K.mkQ_surjective x
    change K.mkQ (b v) = (2 : F) • K.mkQ v
    rw [hb, map_smul]
  unfold movingDet
  dsimp only
  rw [he, LinearMap.det_smul, LinearMap.det_id, hq, pow_one, mul_one]

variable [CharZero F]

theorem movingDet_eq (p : rationalPoints (torus F)) :
    movingDet (adjointDifferential (twist F) p) = 2 := by
  rw [differential]
  exact determinant (dimension F)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem discriminant (p : rationalPoints (torus F)) :
    sqrtDiscriminant (twist F) p = root F := by
  unfold sqrtDiscriminant sqrtMovingDet
  rw [movingDet_eq]
  rfl

/-- Transport a test function on scheme points to scalar coordinates. -/
def scalarTests : SchwartzBruhat (rationalPoints (torus F)) ≃ₗ[ℂ] SchwartzBruhat Fˣ :=
  Hecke.TestFunction.pullback scalarHomeomorph.symm.toHomeomorph

omit [CharZero F] in
theorem scalarTests_conj (f : SchwartzBruhat (rationalPoints (torus F)))
    (p : rationalPoints (torus F)) (x : Fˣ) :
    f ((rationalTwist (twist F)).conj (scalar.symm x) p) =
      scalarTests f ((space F).conj x (scalar p)) := by
  change _ = f (scalar.symm _)
  apply congrArg f
  apply scalar.injective
  rw [scalar_conj, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ] (dg : Measure Fˣ) [dg.IsHaarMeasure]

/-- Use the same Haar normalization on scheme points and on units. -/
def rationalHaar : Measure (rationalPoints (torus F)) := dg.map scalarHomeomorph.symm

instance rationalHaar_haar : (rationalHaar dg).IsHaarMeasure :=
  scalarHomeomorph.symm.isHaarMeasure_map dg

theorem rational_integrable (p : rationalPoints (torus F))
    (f : SchwartzBruhat (rationalPoints (torus F))) :
    Integrable (fun x => f ((rationalTwist (twist F)).conj x p)) (rationalHaar dg) := by
  apply (integrable_map_equiv scalarHomeomorph.symm.toHomeomorph.toMeasurableEquiv _).mpr
  change Integrable (fun x => f ((rationalTwist (twist F)).conj (scalar.symm x) p)) dg
  simp_rw [scalarTests_conj]
  exact orbit_integrable dg (scalar p) (scalarTests f)

theorem rational_integral (p : rationalPoints (torus F))
    (f : SchwartzBruhat (rationalPoints (torus F))) :
    sqrtDiscriminant (twist F) p * (∫ x, f ((rationalTwist (twist F)).conj x p) ∂rationalHaar dg) =
      orbital dg (scalar p) (scalarTests f) := by
  rw [discriminant]
  change root F * _ = root F * (∫ x, scalarTests f ((space F).conj x (scalar p)) ∂dg)
  apply congrArg (root F * ·)
  have h := integral_map_equiv («μ» := dg) scalarHomeomorph.symm.toHomeomorph.toMeasurableEquiv
    (fun x => f ((rationalTwist (twist F)).conj x p))
  refine h.trans ?_
  change (∫ x, f ((rationalTwist (twist F)).conj (scalar.symm x) p) ∂dg) = _
  simp_rw [scalarTests_conj]

end Langlands.Endoscopy.SimultaneousTransfer.Inversion
