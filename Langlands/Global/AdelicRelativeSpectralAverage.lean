import Langlands.Global.AdelicRelativeSpectralAction
import Langlands.Global.AdelicRelativeSpectralBochner
import Langlands.Global.AdelicRelativeSpectralTransformRange

/-! # Test-function averages on the symmetric subspace -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1400000

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace RelativeSpectralData

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {I : Type} [Fintype I]
  {M : I → GroupScheme (Spec (CommRingCat.of F))}
  [∀ i, IsAffine (M i).X.left] [∀ i, LocallyOfFiniteType (M i).X.hom]
  {X : ∀ i, InducingParabolic D (M i)} (S : RelativeSpectralData X)
  {ρ : ∀ i, RealCharacterParameter F (X i).P → Representation ℂ (AdelicGroupPoints F G) (X i).Space}

local notation "H" => AdelicGroupPoints F G

local notation "dh" => (Measure.haar : Measure H)

open ImaginaryAction

theorem families_complete : CompleteSpace S.Families :=
  completeSpace_relativeSymmetricFamilySpace (fun i => (X i).hK) D.rho D.hsmooth D.hcalc
    (fun i => (X i).iU) (fun i => (X i).l) (fun i => (X i).μM) (fun i => (X i).n)
    (fun i => (X i).e) (fun i => (X i).β) S.m S.nP S.hκ S.T S.er S.τ S.hτ S.Mop

theorem finite_compacts_measure (i : I) : IsFiniteMeasureOnCompacts (S.measure i) := by
  let := isFiniteMeasureOnCompacts_spectralMeasure (S.m i)
  have h := S.associated i i
  have hn : S.nP i ≠ 0 := (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨i, Finset.mem_univ _, Fintype.card_pos⟩).ne'
  exact IsFiniteMeasureOnCompacts.smul _ (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 (by exact_mod_cast hn)) ENNReal.coe_ne_top)

variable {A : Representation ℂ (AdelicGroupPoints F G) S.Families} {φ : AdelicGroupPoints F G → ℂ}

private theorem fibre_integral (hr : ∀ i, IsImaginaryInducedAction (X i) (ρ i))
    (hf : ∀ y (Φ : S.Families) i, ∀ᵐ x ∂spectralMeasure (S.m i),
      (A y Φ).val i x = ρ i (S.er i x) y (Φ.val i x))
    (Φ : S.Families) (hc : Continuous φ) (hi : Integrable (fun y => φ y • A y Φ) dh) (i : I) :
    ⇑((∫ y, φ y • A y Φ ∂dh : S.Families).val i) =ᵐ[S.measure i]
      fun x => ∫ y, φ y • (ρ i (S.er i x) y (Φ.val i x) : (X i).Space) ∂dh := by
  let := S.families_complete
  let := S.finite_compacts_measure i
  let U (y : H) (x : Fin (S.m i) → ℝ) : (X i).Space →ₗᵢ[ℂ] (X i).Space :=
    ⟨ρ i (S.er i x) y, (hr i).norm _ _⟩
  let P : S.Families →L[ℂ] Lp (X i).Space 2 (S.measure i) :=
    (PiLp.proj 2 (fun j => Lp (X j).Space 2 (S.measure j)) i).comp S.Families.subtypeL
  refine Langlands.Analysis.coeFn_integral_smul_projection P φ (fun y => A y Φ) (Φ.val i)
    U ?_ hc hi (fun y => Measure.ae_smul_measure (hf y Φ i) _)
  intro v
  change Continuous fun z : H × (Fin (S.m i) → ℝ) => ρ i (S.er i z.2) z.1 v
  let e := (X i).e.symm.toLinearMap.comp
    ((relativeParameterSpace (F := F) (X i).p).subtype.comp (S.er i).toLinearMap)
  have he : Continuous e := e.continuous_of_finiteDimensional
  have h := ((hr i).continuous v).comp ((he.comp continuous_snd).prodMk continuous_fst)
  simpa only [Function.comp_def, e, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.subtype_apply, LinearEquiv.apply_symm_apply] using h

/-- On a smooth packet the integrated action is represented fibre by fibre by
normalized convolution of the inducing forms. -/
theorem average_represents (hr : ∀ i, IsImaginaryInducedAction (X i) (ρ i))
    (ha : ∀ Φ, Continuous fun y => A y Φ)
    (hf : ∀ y (Φ : S.Families) i, ∀ᵐ x ∂spectralMeasure (S.m i),
      (A y Φ).val i x = ρ i (S.er i x) y (Φ.val i x))
    {k : I → ℕ} {v : ∀ i, Fin (k i) → H → ℂ}
    {c : ∀ i, Fin (k i) → (Fin (S.m i) → ℝ) → ℂ} {Φ : S.Families}
    (hΦ : S.Smooth k v c Φ) (hφ : Test D φ) (i : I) :
    ∀ᵐ x ∂S.measure i, (X i).Represents ((∫ y, φ y • A y Φ ∂dh : S.Families).val i x)
      (fun g => ∑ j, c i j x * (X i).hK.inducedConvolution
        (imaginaryParameter F (X i).P (S.er i x)) φ (v i j) g) := by
  have hi : Integrable (fun y => φ y • A y Φ) dh :=
    (hφ.1.smul (ha Φ)).integrable_of_hasCompactSupport (hφ.2.1.smul_right (f' := fun y => A y Φ))
  filter_upwards [S.fibre_integral (ρ := ρ) hr hf Φ hφ.1 hi i, hΦ.2.2 i] with x hx hv
  rw [hx]
  exact average_sum (hr i) (S.er i x) hφ (hΦ.1 i) (fun j => c i j x) hv

end RelativeSpectralData
end Langlands.Global
