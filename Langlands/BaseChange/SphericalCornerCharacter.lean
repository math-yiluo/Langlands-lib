import Langlands.BaseChange.SphericalTwistedTraceRatio
import Langlands.Representation.Hecke.CommutativeCornerFixedLine
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Bounded Hecke characters of a spherical fixed line -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open Langlands.HarmonicAnalysis Langlands.Hecke

namespace Langlands.BaseChange

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)

local notation "M" => fixedVectors ρ K.toSubgroup
local notation "H" => HeckeAlgebra.Corner μ K hK
local notation "κ" => cornerAction μ ρ (And.left hρ) K hK
local notation "test" => fun f : H => HeckeAlgebra.toTestFunction μ
  (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK f)

/-- A nonzero spherical fixed space for a commutative compact-open Hecke corner gives
one bounded character. It measures the ordinary trace and the ratio of each twisted trace
to the twisted trace of the corner unit. -/
def SphericalCornerCharacterStatement : Prop :=
  (∀ f g : H, f * g = g * f) → ρ.IsIrreducible → M ≠ ⊥ →
  InvariantPositiveForm ρ →
  ∃ χ : H →ₐ[ℂ] ℂ,
    (∀ f : H, κ f = χ f • (1 : Module.End ℂ M)) ∧
    (∀ f : H, Character.distribution μ ρ hρ (test f) = χ f) ∧
    (∀ f : H, ‖χ f‖ ≤ ∫ g, ‖(test f) g‖ ∂μ) ∧
    (∀ [IsInvInvariant μ], ∀ f : H, ∃ f' : H,
      test f' = TestFunction.adjoint (test f) ∧ χ f' = starRingEnd ℂ (χ f)) ∧
    ∀ (α : MulAut G) (A : ρ.Equiv (ρ.comp α.toMonoidHom)),
      (∀ g : G, α g ∈ K ↔ g ∈ K) →
      twistedDistribution μ ρ hρ A.toLinearMap (test 1) ≠ 0 ∧
        ∀ f : H, twistedDistribution μ ρ hρ A.toLinearMap (test f) =
          χ f * twistedDistribution μ ρ hρ A.toLinearMap (test 1)

theorem sphericalCornerCharacter : SphericalCornerCharacterStatement μ K hK ρ hρ := by
  classical
  intro hcomm hirr hfix b
  let : Module.Finite ℂ M := hρ.2 K
  have hline := finrank_fixedVectors_eq_one_of_corner_comm μ ρ hρ.1 K hK hcomm hirr
    (hρ.2 K) hfix
  have hEnd : Module.finrank ℂ (Module.End ℂ M) = 1 := by
    rw [Module.finrank_linearMap, hline, one_mul]
  let e : ℂ ≃ₐ[ℂ] Module.End ℂ M := AlgEquiv.ofBijective
    (Algebra.ofId ℂ (Module.End ℂ M)) (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hEnd)
  let χ : H →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp κ
  have ha (f : H) : κ f = χ f • (1 : Module.End ℂ M) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (e.apply_symm_apply (κ f)).symm
  obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff _).mp hfix
  have hcontrol (f : H) := sphericalCornerScalarControl μ K hK ρ hρ χ ha b ⟨x, hx⟩ hne f
  refine ⟨χ, ha, ?_, fun f => (hcontrol f).1, ?_, ?_⟩
  · intro f
    have hf := Character.distribution_eq_fixedVectors μ ρ hρ K f.property
    change Character.distribution μ ρ hρ (test f) = LinearMap.trace ℂ M (κ f) at hf
    rw [hf, ha, map_smul, LinearMap.trace_one, hline, Nat.cast_one, smul_eq_mul, mul_one]
  · intro _ f
    let f' : H := (HeckeAlgebra.Corner.toBiInvariant μ K hK).symm
      ⟨TestFunction.adjoint (test f), TestFunction.adjoint_mem_biInvariant f.property⟩
    have he : test f' = TestFunction.adjoint (test f) := rfl
    exact ⟨f', he, (hcontrol f).2 f' he⟩
  · intro α A hα
    refine ⟨?_, sphericalTwistedTraceRatio μ K hK ρ hρ χ ha α A hα⟩
    let R := fixedVectorsTwistEquiv hα A
    let z := e.symm R.toLinearMap
    have hR : R.toLinearMap = z • (1 : Module.End ℂ M) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (e.apply_symm_apply R.toLinearMap).symm
    have hzn : z ≠ 0 := by
      intro hz
      have he := LinearMap.congr_fun hR (⟨x, hx⟩ : M)
      rw [hz, zero_smul, LinearMap.zero_apply] at he
      exact hne (congrArg Subtype.val (R.injective (he.trans R.map_zero.symm)))
    rw [twistedDistribution_corner μ hρ A K hK hα, map_one, Module.End.one_eq_id,
      LinearMap.id_comp, hR, map_smul, LinearMap.trace_one, hline, Nat.cast_one, smul_eq_mul, mul_one]
    exact hzn

end Langlands.BaseChange
