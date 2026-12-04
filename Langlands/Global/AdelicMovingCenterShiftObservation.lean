import Langlands.Global.AdelicEisensteinRegularizedPairingSpectralSeparation
import Langlands.Representation.Archimedean.EnvelopingInduction
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Scalar observations after two parameter-dependent centre operations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global

open Algebra.EnvelopingCharacterShift Archimedean.InfinitesimalCharacter

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U

open scoped Pointwise in
private theorem exists_finite_shiftSubmodule (a : U) :
    ∃ V : Submodule ℂ U, V.FG ∧
      ∀ (μ : L →ₗ[ℂ] ℂ) (hμ : ∀ X Y, μ ⁅X, Y⁆ = 0), shift μ hμ a ∈ V := by
  induction a using envInduction with
  | algebraMap c =>
    refine ⟨ℂ ∙ algebraMap ℂ U c, Submodule.fg_span_singleton _, fun μ hμ => ?_⟩
    rw [AlgHom.commutes]
    exact Submodule.mem_span_singleton_self _
  | «ι» X =>
    let V := ℂ ∙ (UniversalEnvelopingAlgebra.ι ℂ X : U)
    let W := ℂ ∙ (1 : U)
    refine ⟨V ⊔ W, (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _),
      fun μ hμ => ?_⟩
    rw [shift_ι, Algebra.algebraMap_eq_smul_one]
    exact (V ⊔ W).add_mem
      ((le_sup_left : V ≤ V ⊔ W) (Submodule.mem_span_singleton_self _))
      ((le_sup_right : W ≤ V ⊔ W) (W.smul_mem _ (Submodule.mem_span_singleton_self _)))
  | mul a b ha hb =>
    obtain ⟨V, hV, ha⟩ := ha
    obtain ⟨W, hW, hb⟩ := hb
    refine ⟨V * W, hV.mul hW, fun μ hμ => ?_⟩
    rw [map_mul]
    exact Submodule.mul_mem_mul (ha μ hμ) (hb μ hμ)
  | add a b ha hb =>
    obtain ⟨V, hV, ha⟩ := ha
    obtain ⟨W, hW, hb⟩ := hb
    refine ⟨V ⊔ W, hV.sup hW, fun μ hμ => ?_⟩
    rw [map_add]
    exact (V ⊔ W).add_mem ((le_sup_left : V ≤ V ⊔ W) (ha μ hμ))
      ((le_sup_right : W ≤ V ⊔ W) (hb μ hμ))

/-- Continuity of scalar observations is preserved when a fixed input to the
parameter-dependent coefficient map is first shifted by a continuous family of
Lie-algebra characters. -/
def MovingCenterShiftObservationStatement : Prop :=
  ∀ {E D : Type*} [TopologicalSpace E] [AddCommGroup D] [Module ℂ D]
    (μ : E → L →ₗ[ℂ] ℂ) (hμ : ∀ t X Y, μ t ⁅X, Y⁆ = 0),
    (∀ X : L, Continuous fun t => μ t X) →
    ∀ (q : E → Z →ₗ[ℂ] D) (ℓ : D →ₗ[ℂ] ℂ),
    (∀ z : Z, Continuous fun t => ℓ (q t z)) →
    ∀ a : Z, Continuous fun t => ℓ (q t (centerShift (μ t) (hμ t) a))

theorem continuous_movingCenterShift_observation : MovingCenterShiftObservationStatement (L := L) := by
  classical
  intro E D _ _ _ μ hμ hcont q ℓ hq a
  obtain ⟨W, hW, ha⟩ := exists_finite_shiftSubmodule a.val
  let V := W.comap (Subalgebra.val Z).toLinearMap
  let ι : V →ₗ[ℂ] W :=
    ((Subalgebra.val Z).toLinearMap.comp V.subtype).codRestrict W fun v => v.property
  let : FiniteDimensional ℂ W := (Submodule.fg_iff_finiteDimensional _).mp hW
  let : FiniteDimensional ℂ V := FiniteDimensional.of_injective ι fun v w h => by
    exact Subtype.ext (Subtype.ext (congrArg (fun x : W => x.val) h))
  let b := Module.finBasis ℂ V
  let v (t : E) : V := ⟨centerShift (μ t) (hμ t) a, ha (μ t) (hμ t)⟩
  have hb (i : Fin (Module.finrank ℂ V)) : Continuous fun t => b.repr (v t) i := by
    let C : V →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp b.repr.toLinearMap
    obtain ⟨C', hC'⟩ := LinearMap.exists_extend (p := V) C
    have he (t : E) : b.repr (v t) i = C' (centerShift (μ t) (hμ t) a) :=
      (LinearMap.congr_fun hC' (v t)).symm
    simp_rw [he]
    exact continuous_centerShift_observation μ hμ hcont (AlgHom.id ℂ _) a C'
  have he (t : E) :
      ℓ (q t (centerShift (μ t) (hμ t) a)) =
        ∑ i, b.repr (v t) i * ℓ (q t (b i).val) := by
    have h := congrArg (fun w : V => ℓ (q t w.val)) (b.sum_repr (v t))
    simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul] using h.symm
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => (hb i).mul (hq (b i).val)

end Langlands.Global
