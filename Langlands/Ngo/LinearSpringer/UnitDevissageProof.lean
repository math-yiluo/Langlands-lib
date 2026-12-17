import Langlands.Ngo.LinearSpringer.UnitDevissageStatement

/-! # The unit dévissage of the linear local Picard group: proof -/

universe u v

namespace Langlands.Ngo.LinearSpringer

variable {K : Type u} [Field K] (P : Polynomial (PowerSeries K))

/-- For `P` monic, the units of `B` lie in the units of the normalization. -/
theorem orderUnits_le_normalizationUnits (hP : P.Monic) :
    orderUnits P ≤ normalizationUnits P := by
  rintro _ ⟨u, rfl⟩
  refine ⟨Units.map (orderToNormalization P hP).toMonoidHom u, ?_⟩
  ext
  rfl

theorem unitDevissage : UnitDevissageStatement.{u, v} := by
  intro K _ P hP
  refine ⟨orderUnits_le_normalizationUnits P hP, ?_⟩
  intro A _ w hw hker
  have hle : orderUnits P ≤ w.ker := hker ▸ orderUnits_le_normalizationUnits P hP
  refine ⟨QuotientGroup.lift (orderUnits P) w hle, fun e => rfl, ?_, ?_⟩
  · intro a
    obtain ⟨e, rfl⟩ := hw a
    exact ⟨QuotientGroup.mk e, rfl⟩
  · ext x
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective x
    rw [MonoidHom.mem_ker, QuotientGroup.lift_mk, ← MonoidHom.mem_ker, hker, Subgroup.mem_map]
    constructor
    · intro he
      exact ⟨e, he, rfl⟩
    · rintro ⟨e', he', h⟩
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq] at h
      have h2 := (normalizationUnits P).mul_mem he' (orderUnits_le_normalizationUnits P hP h)
      simpa using h2

end Langlands.Ngo.LinearSpringer
