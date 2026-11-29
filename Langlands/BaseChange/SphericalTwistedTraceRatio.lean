import Langlands.BaseChange.TwistedCharacterSeparation
import Langlands.Representation.Unitary.IntegratedHeckeScalarControl

/-! # Twisted trace ratios on a scalar Hecke corner -/

noncomputable section

universe u v

open MeasureTheory MeasureTheory.Measure
open Langlands.HarmonicAnalysis

namespace Langlands.BaseChange

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)

local notation "M" => fixedVectors ρ K.toSubgroup
local notation "H" => Hecke.HeckeAlgebra.Corner μ K hK
local notation "test" => fun f : H =>
  Hecke.HeckeAlgebra.toTestFunction μ (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK f)

/-- A scalar corner action makes each twisted trace a multiple of the twisted
trace of the corner unit, with no normalization of the fixed-space twist. -/
def SphericalTwistedTraceRatioStatement : Prop :=
  ∀ (χ : H →ₐ[ℂ] ℂ),
    (∀ f : H, Hecke.cornerAction μ ρ hρ.1 K hK f = χ f • (1 : Module.End ℂ M)) →
    ∀ (α : MulAut G) (A : ρ.Equiv (ρ.comp α.toMonoidHom)),
      (∀ g : G, α g ∈ K ↔ g ∈ K) →
      ∀ f : H, twistedDistribution μ ρ hρ A.toLinearMap (test f) =
        χ f * twistedDistribution μ ρ hρ A.toLinearMap (test 1)

theorem sphericalTwistedTraceRatio : SphericalTwistedTraceRatioStatement μ K hK ρ hρ := by
  intro χ hχ α A hα f
  let : Module.Finite ℂ M := hρ.2 K
  rw [twistedDistribution_corner μ hρ A K hK hα f,
    twistedDistribution_corner μ hρ A K hK hα 1,
    hχ f, map_one, LinearMap.smul_comp, map_smul, smul_eq_mul]

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
/-- Every vector in the fixed space has the corner eigenvalue under the actual Hecke test. -/
theorem integratedAction_eq_smul_of_cornerScalar (χ : H →ₐ[ℂ] ℂ)
    (hχ : ∀ f : H, Hecke.cornerAction μ ρ hρ.1 K hK f = χ f • (1 : Module.End ℂ M))
    (f : H) (x : M) :
    Hecke.integratedAction μ ρ hρ.1 (test f) x.val = χ f • x.val := by
  have h := congrArg (fun T : Module.End ℂ M => (T x : V)) (hχ f)
  exact h

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
/-- The scalar action on a nonzero fixed vector in a unitarizable representation
has the uniform `L¹` bound and the conjugation rule for adjoint tests. -/
theorem sphericalCornerScalarControl (χ : H →ₐ[ℂ] ℂ)
    (hχ : ∀ f : H, Hecke.cornerAction μ ρ hρ.1 K hK f = χ f • (1 : Module.End ℂ M))
    (b : InvariantPositiveForm ρ) (x : M) (hx : x.val ≠ 0)
    (f : H) :
    ‖χ f‖ ≤ (∫ g, ‖(test f) g‖ ∂μ) ∧
      ∀ [IsInvInvariant μ] (f' : H), test f' = Hecke.TestFunction.adjoint (test f) →
        χ f' = starRingEnd ℂ (χ f) := by
  have h := integratedHeckeScalarControl μ hρ.1 b (test f) hx
    (integratedAction_eq_smul_of_cornerScalar μ K hK ρ hρ χ hχ f x)
  refine ⟨h.1, ?_⟩
  intro _ f' hf'
  apply h.2
  rw [← hf']
  exact integratedAction_eq_smul_of_cornerScalar μ K hK ρ hρ χ hχ f' x

end Langlands.BaseChange
