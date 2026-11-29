import Langlands.Algebra.RenardLocalizationStabilityProof
import Langlands.Representation.Jacquet.CompressionStableImageLocalizationStatement

/-! # Localization at a stabilized compact compression

Proof of `CompressionStableImageLocalizationStatement`, the localization
clause of Renard 2026, VI.9.1, Proposition, printed page 197 / PDF page 203.
The argument is the stable-power localization argument of Appendix C.II,
Proposition, printed page 279 / PDF page 285, applied at a positive
stationary exponent of the compressed action.
-/

set_option autoImplicit false

universe uG uV

namespace Langlands.Jacquet

open Renard.EndomorphismLocalization

/-- The restriction of the canonical map to the stable image is invertible,
and its inverse identifies the canonical map with the complementary projection. -/
theorem compressionStableImageLocalization :
    CompressionStableImageLocalizationStatement.{uG, uV} := by
  intro G _ _ _ V _ _ ρ hρ K hK g b h
  let C := compressedAction ρ hρ K hK g
  let S := stableImage ρ hρ K hK g
  let D := powerKernelSup ρ hρ K hK g
  let n := max b 1
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right b 1)
  have hstationary := h.mono (Nat.le_max_left b 1)
  have hS : S = LinearMap.range (C ^ n) := (hstationary.1 n le_rfl).1
  obtain ⟨hker, hrange⟩ :=
    compactCompressionStablePower_of_stationaryFrom ρ hρ K hK g hstationary
  have hbij : Function.Bijective ((iota C).comp S.subtype) := by
    rw [hS]
    exact ⟨StabilityProof.iota_comp_subtype_injective C hn hker,
      StabilityProof.iota_comp_subtype_surjective C hn hker hrange⟩
  let e : Localized C ≃ₗ[ℂ] S :=
    (LinearEquiv.ofBijective ((iota C).comp S.subtype) hbij).symm
  have hinv (s : S) : e.symm s = iota C (s : fixedVectors ρ K.toSubgroup) := rfl
  have hintertwine :
      e.toLinearMap.comp (localizedEnd C) =
        (stableImageAction ρ hρ K hK g).comp e.toLinearMap := by
    apply LinearMap.ext
    intro z
    change e (localizedEnd C z) = stableImageAction ρ hρ K hK g (e z)
    apply e.symm.injective
    rw [e.symm_apply_apply, hinv, stableImageAction_apply, iota_intertwines,
      ← hinv, e.symm_apply_apply]
  have hprojection : e.toLinearMap.comp (iota C) = S.projectionOnto D h.2.symm := by
    apply LinearMap.ext
    intro x
    change e (iota C x) = S.projectionOnto D h.2.symm x
    apply e.symm.injective
    rw [e.symm_apply_apply, hinv]
    have hD : x - (S.projectionOnto D h.2.symm x : fixedVectors ρ K.toSubgroup) ∈ D :=
      Submodule.sub_projection_mem (show IsCompl S D from h.2.symm) x
    have hk : LinearMap.ker (iota C) = D := ker_iota_eq_iSup C
    apply sub_eq_zero.mp
    rw [← map_sub, ← LinearMap.mem_ker, hk]
    exact hD
  refine ⟨e, ⟨hintertwine, hprojection⟩, ?_⟩
  rintro e' ⟨-, he'⟩
  apply LinearEquiv.ext
  intro z
  obtain ⟨s, rfl⟩ := hbij.2 z
  exact LinearMap.congr_fun (he'.trans hprojection.symm) (s : fixedVectors ρ K.toSubgroup)

end Langlands.Jacquet
