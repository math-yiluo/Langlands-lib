import Langlands.Endoscopy.EllipticSL2.RealHilbert
import Langlands.Global.ArchimedeanCharacterSmoothness

/-! # Smoothness of the auxiliary character over the reals -/

noncomputable section

open scoped ContDiff

namespace Langlands.Endoscopy.EllipticSL2

open RealSheets Global

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
private local instance : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional

variable {d : ℝ} [Fact (¬ IsSquare d)]

/-- A choice of complex coordinates on a nonsplit real quadratic algebra. -/
def complexCoordinates (d : ℝ) [Fact (¬ IsSquare d)] : Extension d ≃ₐ[ℝ] ℂ :=
  let τ : Extension d →ₐ[ℝ] ℂ := IsAlgClosed.lift
  AlgEquiv.ofBijective τ ⟨τ.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := τ.toLinearMap)
      ((Algebra.IsQuadraticExtension.finrank_eq_two ℝ (Extension d)).trans
        Complex.finrank_real_complex.symm)).mp τ.injective⟩

/-- A continuous character expressed in a complex coordinate. -/
def inComplexCoordinates (e : Extension d ≃ₐ[ℝ] ℂ) (ρ : (Extension d)ˣ →ₜ* ℂˣ) :
    ℂˣ →ₜ* ℂˣ where
  toMonoidHom := ρ.toMonoidHom.comp (Units.map e.symm.toMonoidHom)
  continuous_toFun := by
    have hc : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
    apply ρ.continuous.comp
    rw [Units.continuous_iff]
    exact ⟨hc.comp Units.continuous_val,hc.comp Units.continuous_coe_inv⟩

omit [Fact (¬ IsSquare d)] in
theorem inComplexCoordinates_apply (e : Extension d ≃ₐ[ℝ] ℂ) (ρ : (Extension d)ˣ →ₜ* ℂˣ)
    (y : (Extension d)ˣ) :
    inComplexCoordinates e ρ (Units.map e.toMonoidHom y) = ρ y := by
  apply congrArg ρ
  exact Units.ext (e.symm_apply_apply y.val)

theorem auxiliaryCharacter_smooth (ρ : (Extension d)ˣ →ₜ* ℂˣ) :
    (fun y => (ρ y : ℂ)) ∈ smoothUnits d := by
  let e := complexCoordinates d
  let ψ := inComplexCoordinates e ρ
  let L : ℝ × ℝ →ₗ[ℝ] ℂ :=
    { toFun := fun p => e ⟨p.1,p.2⟩
      map_add' := fun p q => map_add e (⟨p.1,p.2⟩ : Extension d) (⟨q.1,q.2⟩ : Extension d)
      map_smul' := fun c p => map_smul e.toLinearMap c (⟨p.1,p.2⟩ : Extension d) }
  refine ⟨unitsCharacterExtension ψ ∘ L, ?_, fun y => ?_⟩
  · intro p hp
    obtain ⟨y,rfl⟩ := (unitDomain_iff p).mp hp
    have hL : ContDiff ℝ ∞ L := L.toContinuousLinearMap.contDiff
    exact ((contDiffAt_unitsCharacterExtension ψ (Units.map e.toMonoidHom y)).comp
      (y.val.re,y.val.im) hL.contDiffAt).contDiffWithinAt
  · change (ρ y : ℂ) = unitsCharacterExtension ψ (Units.map e.toMonoidHom y).val
    rw [unitsCharacterExtension_unit, inComplexCoordinates_apply]

theorem smoothUnits_continuous {g : (Extension d)ˣ → ℂ} (hg : g ∈ smoothUnits d) :
    Continuous g := by
  obtain ⟨G,hG,h⟩ := hg
  let L : Extension d →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x => (x.re,x.im)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [show g = G ∘ L ∘ Units.val from funext h]
  exact hG.continuousOn.comp_continuous
    ((IsModuleTopology.continuous_of_linearMap L).comp Units.continuous_val) unitDomain_mem

theorem auxiliaryCharacter_smooth_iff (ρ : (Extension d)ˣ →* ℂˣ) :
    (fun y => (ρ y : ℂ)) ∈ smoothUnits d ↔ Continuous ρ := by
  constructor
  · intro h
    have hc := smoothUnits_continuous h
    rw [Units.continuous_iff]
    exact ⟨hc, by simpa only [Function.comp_def, map_inv] using hc.comp continuous_inv⟩
  · intro hc
    exact auxiliaryCharacter_smooth ⟨ρ,hc⟩

attribute [local instance high] torusTopology

theorem torusCharacter_smooth_iff (θ : Torus d →* ℂˣ) :
    (fun z => (θ z : ℂ)) ∈ torusTests d ↔ Continuous θ := by
  rw [← smoothUnits_hilbertMap_iff, (hilbertMap_isQuotientMap d).continuous_iff (g := θ)]
  exact auxiliaryCharacter_smooth_iff (θ.comp (hilbertMap d))

end Langlands.Endoscopy.EllipticSL2
