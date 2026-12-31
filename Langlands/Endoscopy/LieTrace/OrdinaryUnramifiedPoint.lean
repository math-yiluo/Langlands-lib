import Langlands.Endoscopy.LieTrace.OrdinaryUnramifiedBase
import Langlands.Endoscopy.Weighted.OrdinaryToralLift
import Langlands.Endoscopy.Weighted.LocalModelTorsor
import Langlands.GroupScheme.Descent.FiniteUnramifiedTensor

/-! # Equivariant unramified points with unit root valuations -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GroupScheme.Descent.FiniteUnramified LocalGalois LocalGalois.Separable
open Nonstandard IsLocalRing
open scoped ValuativeRel

universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ]
local notation "Ω" => SeparableClosure F

namespace ToralPoint
section Stage
local instance : NontriviallyNormedField F := localNormedField F
local instance : IsUltrametricDist F := localNormedField_ultrametric F
local instance : CompleteSpace F := localNormedField_complete F
local instance : Finite (ResidueField (baseIntegers F)) := localResidue_finite F

variable (E : IntermediateField F (SeparableClosure F)) [FiniteDimensional F E] [IsGalois F E]
    (hE : ArithmeticUnramified F E)
local notation "O" => extensionIntegers F E
local notation "k₀" => ResidueField (baseIntegers F)
local notation "k₁" => ResidueField (extensionIntegers F E)

/-- Action on the integers of a finite unramified extension indexed by
the residue Galois group. -/
def integerAction : Gal(k₁/k₀) →* RingAut O :=
  let e := MulEquiv.ofBijective (residueHom F E) (unramified_residueHom_bijective F E hE)
  MonoidHom.mk' (fun σ => (integerAut F E (e.symm σ)).toRingEquiv) (by
    intro σ τ
    rw [map_mul]
    rfl)

theorem integerAction_residue (σ : Gal(k₁/k₀)) (x : O) :
    residue O (integerAction E hE σ x) = σ (residue O x) := by
  let e := MulEquiv.ofBijective (residueHom F E) (unramified_residueHom_bijective F E hE)
  change residue O (integerAut F E (e.symm σ) x) = _
  rw [← residueHom_apply]
  exact DFunLike.congr_fun (e.apply_symm_apply σ) _

private theorem exists_integer_point (ρ : Gal(E/F) →* D.datum.Aut)
    (hW : IsUnit (Nat.card D.datum.weylGroup : 𝓀[F])) (hq : Nat.card D.I < Nat.card 𝓀[F])
    (hu : ArithmeticUnramified F E) :
    ∃ Y : D.X →ₗ[ℤ] O, (∀ i, IsUnit (Y (D.datum.root i))) ∧
      ∀ σ : Gal(E/F), ∀ χ, integerAut F E σ (Y χ) = Y ((ρ σ).weightEquiv χ) := by
  let e := MulEquiv.ofBijective (residueHom F E) (unramified_residueHom_bijective F E hu)
  let w : Gal(k₁/k₀) →* (D.X ≃ₗ[ℤ] D.X) :=
    (RootPairing.Equiv.weightHom D.datum).comp (ρ.comp e.symm.toMonoidHom)
  have hW' : IsUnit (Nat.card D.datum.weylGroup : k₀) := by
    simpa only [map_natCast] using hW.map (localResidueEquiv F).symm
  have hq' : Nat.card D.I < Nat.card k₀ := by
    rwa [Nat.card_congr (localResidueEquiv F).toEquiv]
  obtain ⟨Y, hY, hf⟩ := exists_lift_regular (D := D) w (integerAction E hu) (residue O)
    residue_surjective (integerAction_residue E hu) hW' hq'
  refine ⟨Y, fun i => (residue_ne_zero_iff_isUnit _).mp (hY i), fun σ χ => ?_⟩
  have h := hf (e σ) χ
  change integerAut F E (e.symm (e σ)) (Y χ) = Y ((ρ (e.symm (e σ))).weightEquiv χ) at h
  rwa [e.symm_apply_apply] at h

private theorem exists_stage_point (ρ : Gal(E/F) →* D.datum.Aut)
    (hW : IsUnit (Nat.card D.datum.weylGroup : 𝓀[F])) (hq : Nat.card D.I < Nat.card 𝓀[F])
    (hin : E ≤ inertiaFixedField F) :
    ∃ Z : ToralPoint D Ω, UnramifiedRegular F Z ∧
      ∀ (σ : Gal(Ω/F)) χ, σ (Z χ) = Z ((ρ (σ.restrictNormal E)).weightEquiv χ) := by
  obtain ⟨Y, hY, hf⟩ := exists_integer_point E ρ hW hq ((finiteUnramifiedMaximality F E).mp hin)
  let j : O →+* sepClosureIntegers F := (integerInclusion F Ω E).toRingHom
  let Z : ToralPoint D Ω := ((sepClosureIntegers F).subtype.comp j).toAddMonoidHom.toIntLinearMap.comp Y
  have hZ (χ) : 0 ≤ LocalField.algebraicExtensionAddValuation F Ω (Z χ) :=
    (mem_sepClosureIntegers_iff_addValuation _).mp (j (Y χ)).property
  refine ⟨Z, ⟨fun χ => hin ((Y χ : E).property), hZ, fun i => ?_⟩, fun σ χ => ?_⟩
  · refine le_antisymm (not_lt.mp ?_) (hZ _)
    exact fun h => (residue_ne_zero_iff_isUnit _).mpr ((hY i).map j)
      ((residue_eq_zero_iff_addValuation (j (Y (D.datum.root i)))).mpr h)
  · change σ (Y χ : E) = (Y ((ρ (σ.restrictNormal E)).weightEquiv χ) : E).val
    rw [← hf]
    exact (σ.restrictNormal_commutes E (Y χ : E)).symm

end Stage

open private LocalModel.exists_unramified_stage from Langlands.Endoscopy.Weighted.LocalModelTorsor

/-- Construct a toral point equivariant for any action through the unramified
quotient, with all ambient roots units. -/
theorem exists_unramifiedRegular (π : UnramifiedQuotient F Γ) (ρ : Γ →* D.datum.Aut)
    (hW : IsUnit (Nat.card D.datum.weylGroup : 𝓀[F])) (hq : Nat.card D.I < Nat.card 𝓀[F]) :
    ∃ Z : ToralPoint D Ω, UnramifiedRegular F Z ∧
      ∀ (σ : Gal(Ω/F)) χ, σ (Z χ) = Z ((ρ (π.proj σ)).weightEquiv χ) := by
  obtain ⟨E, _, _, hin, ψ, hψ⟩ := LocalModel.exists_unramified_stage π
  obtain ⟨Z, hZ, hf⟩ := exists_stage_point E (ρ.comp ψ) hW hq hin
  refine ⟨Z, hZ, fun σ χ => ?_⟩
  rw [hf, MonoidHom.comp_apply, hψ]

end ToralPoint
end Langlands.Endoscopy.Weighted
