import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ActionLevel

/-! # Continuity of the cyclic action on upper similitude points -/

noncomputable section

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

/-- The generator acts continuously on the upper matrix algebra. -/
theorem continuous_matrixAction : Continuous D.matrixAction := by
  have h : Continuous fun X : D.upper.unitary.R => fun k (i j : Fin n) =>
      D.coefficientAction (fun w => X w i j) k :=
    continuous_pi fun k => continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply k).comp (D.continuous_coefficientAction.comp
        (continuous_pi fun w => (continuous_apply j).comp ((continuous_apply i).comp
          (continuous_apply w))))
  exact h

/-- The generator acts continuously on the ambient matrix units. -/
theorem continuous_ambientAction : Continuous D.ambientAction := by
  rw [Units.continuous_iff]
  exact ⟨D.continuous_matrixAction.comp Units.continuous_val,
    D.continuous_matrixAction.comp Units.continuous_coe_inv⟩

/-- The generator acts continuously on the units of the unramified algebra. -/
theorem continuous_generatorUnits :
    Continuous (Units.map D.generator.toRingHom.toMonoidHom : D.extension.Lˣ → D.extension.Lˣ) :=
  Units.continuous_map (D.extension.continuous_algEquiv D.generator)

variable [NeZero n]

/-- The cyclic action on the upper similitude group is continuous. -/
theorem continuous_action : Continuous D.action := by
  have hpair : Continuous fun g : D.upper.G =>
      ((D.ambientAction (D.upper.matrixUnit g), Units.map D.generator.toRingHom.toMonoidHom
        (D.upper.multiplier g)) : D.upper.H × D.extension.Lˣ) :=
    (D.continuous_ambientAction.comp D.upper.continuous_matrixUnit).prodMk
      (D.continuous_generatorUnits.comp (continuous_snd.comp continuous_subtype_val))
  refine continuous_induced_rng.mpr (hpair.congr fun g => ?_)
  exact (Prod.ext (D.action_matrixUnit g) (D.action_multiplier g)).symm

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
