import Langlands.Representation.Archimedean.AdmissibleGKSchur
import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence
import Langlands.Representation.RealReductive.IrreducibleGKInfinitesimalCharacterStatement

/-! # Proof of scalar central action on irreducible Harish-Chandra modules -/

namespace Langlands.RealReductive

open Langlands.Archimedean

set_option autoImplicit false

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

theorem irreducibleGKInfinitesimalCharacter :
    IrreducibleGKInfinitesimalCharacterStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R E _ _ ρ dπ hGK hAdm hIrr hCenter
  apply exists_hasSpecifiedInfinitesimalCharacter R dπ
  intro z hz
  refine hIrr.exists_eq_algebraMap_of_commute hAdm hGK.1 hGK.2.1
    (envelopingAction dπ z) ?_ ?_
  · intro k
    apply LinearMap.ext
    intro x
    have h := rep_lift_eq R hGK k z x
    rw [hCenter k z hz] at h
    exact h.symm
  · intro X
    apply Commute.symm
    change dπ X * envelopingAction dπ z = envelopingAction dπ z * dπ X
    have h := congrArg (envelopingAction dπ)
      ((Subalgebra.mem_center_iff.mp hz) (UniversalEnvelopingAlgebra.ι ℂ X))
    simpa only [map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] using h

end Langlands.RealReductive
