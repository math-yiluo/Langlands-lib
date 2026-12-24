import Langlands.Stabilization.Ordinary.Spectral.CentralCharacters
import Langlands.Representation.Unitary.CentralCharacterProof
import Langlands.Representation.Hecke.IntegratedConvolution
import Langlands.BaseChange.TwistedCharacter.Basic

/-! # Central characters of local traces and real height twists -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.BaseChange
open Langlands.Stabilization.Local

namespace Langlands.Stabilization.Ordinary.Spectral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Left translation on compact tests by an element of the full centre. -/
def centralTranslation (z : Subgroup.center G) : Module.End ℂ (SchwartzBruhat G) :=
  (Hecke.TestFunction.leftTranslate (z : G)).toLinearMap

section Traces

variable [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (dg : Measure G) [IsFiniteMeasureOnCompacts dg] [dg.IsMulLeftInvariant]
  (π : Representation ℂ G V) (hπ : IsAdmissible π)

theorem twistedDistribution_mem_centralSpace (A : Module.End ℂ V)
    {ω : Subgroup.center G → ℂ} (hω : ∀ (z : Subgroup.center G) (v : V), π z v = ω z • v) :
    twistedDistribution dg π hπ A ∈ centralSpace centralTranslation ω := by
  rw [mem_centralSpace]
  intro z
  ext f
  rw [LinearMap.comp_apply, LinearMap.smul_apply, twistedDistribution_apply,
    twistedDistribution_apply, ← map_smul]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  ext v
  change Hecke.integratedAction dg π hπ.1 (Hecke.TestFunction.leftTranslate (z : G) f) (A v) =
    ω z • Hecke.integratedAction dg π hπ.1 f (A v)
  rw [Hecke.integratedAction_leftTranslate, hω]

theorem distribution_unitary (hi : π.IsIrreducible) (hu : IsUnitarizable π) :
    ∃ ω : Subgroup.center G → ℂ, (∀ z, ‖ω z‖ = 1) ∧
      Character.distribution dg π hπ ∈ centralSpace centralTranslation ω := by
  obtain ⟨χ⟩ := unitarizableCentralCharacter π hπ hi hu
  refine ⟨fun z => (χ.character z : ℂ), χ.norm_eq_one, ?_⟩
  rw [← twistedDistribution_one]
  exact twistedDistribution_mem_centralSpace dg π hπ 1 χ.acts

end Traces

variable {B : Type*} [AddCommGroup B] (D : HeightChart G B) (l : B →+ ℝ)

/-- Multiply by the positive real character given by the linear height.
The affine origin of the chart does not enter the twist. -/
def realHeightTwist : Module.End ℂ (SchwartzBruhat G) :=
  Distribution.multiplyTest ⟨_, D.loc.comp fun x => (Real.exp (l x) : ℂ)⟩

omit [IsTopologicalGroup G] in
theorem realHeightTwist_apply (f : SchwartzBruhat G) (g : G) :
    realHeightTwist D l f g = Real.exp (l (D.linear (Additive.ofMul g))) * f g := rfl

theorem realHeightTwist_translate (z : Subgroup.center G) (f : SchwartzBruhat G) :
    realHeightTwist D l (centralTranslation z f) =
      (Real.exp (l (D.linear (Additive.ofMul (z : G)))) : ℂ) •
        centralTranslation z (realHeightTwist D l f) := by
  ext g
  change (Real.exp (l (D.linear (Additive.ofMul g))) : ℂ) * f ((z : G)⁻¹ * g) =
    (Real.exp (l (D.linear (Additive.ofMul (z : G)))) : ℂ) *
      realHeightTwist D l f ((z : G)⁻¹ * g)
  rw [realHeightTwist_apply, ofMul_mul, ofMul_inv, map_add, map_neg,
    map_add, map_neg, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel_left]

theorem realHeightTwist_central {ω : Subgroup.center G → ℂ}
    {U : Distribution G} (hu : U ∈ centralSpace centralTranslation ω) :
    U.comp (realHeightTwist D l) ∈ centralSpace centralTranslation
      (fun z => Real.exp (l (D.linear (Additive.ofMul (z : G)))) * ω z) := by
  rw [mem_centralSpace]
  intro z
  ext f
  have hz := DFunLike.congr_fun ((mem_centralSpace _ _).mp hu z) (realHeightTwist D l f)
  rw [LinearMap.comp_apply, LinearMap.smul_apply] at hz
  rw [LinearMap.comp_apply, LinearMap.comp_apply, realHeightTwist_translate, map_smul,
    LinearMap.smul_apply, LinearMap.comp_apply, mul_smul, hz]

/-- If every height has a positive multiple coming from the centre, a real
height twist between forms of unitary central character changes nothing. -/
theorem realHeightTwist_eq_of_unitary
    (hZ : ∀ g : G, ∃ n : ℕ, n ≠ 0 ∧ ∃ z : Subgroup.center G,
      D.linear (Additive.ofMul (z : G)) = n • D.linear (Additive.ofMul g))
    {ω ν : Subgroup.center G → ℂ} (hω : ∀ z, ‖ω z‖ = 1) (hν : ∀ z, ‖ν z‖ = 1)
    {U : Distribution G} (hu : U ∈ centralSpace centralTranslation ω)
    (ht : U.comp (realHeightTwist D l) ∈ centralSpace centralTranslation ν) :
    U.comp (realHeightTwist D l) = U := by
  by_cases he : U.comp (realHeightTwist D l) = 0
  · rw [he]
    ext f
    have hf : realHeightTwist D l (realHeightTwist D (-l) f) = f := by
      ext g
      rw [realHeightTwist_apply, realHeightTwist_apply, AddMonoidHom.neg_apply,
        ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one, one_mul]
    exact (DFunLike.congr_fun he (realHeightTwist D (-l) f) |>.symm).trans (congrArg U hf)
  have hz (z : Subgroup.center G) : l (D.linear (Additive.ofMul (z : G))) = 0 := by
    have E := ((mem_centralSpace _ _).mp (realHeightTwist_central D l hu) z).symm.trans
      ((mem_centralSpace _ _).mp ht z)
    have hn := congrArg norm (smul_left_injective ℂ he E)
    rw [norm_mul, hω, hν, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at hn
    exact Real.exp_injective (hn.trans Real.exp_zero.symm)
  have hg (g : G) : l (D.linear (Additive.ofMul g)) = 0 := by
    obtain ⟨n, hn, z, h⟩ := hZ g
    have hz' := hz z
    rw [h, map_nsmul, nsmul_eq_mul] at hz'
    exact (mul_eq_zero.mp hz').resolve_left (Nat.cast_ne_zero.mpr hn)
  ext f
  apply congrArg U
  ext g
  rw [realHeightTwist_apply, hg, Real.exp_zero, Complex.ofReal_one, one_mul]

end Langlands.Stabilization.Ordinary.Spectral
