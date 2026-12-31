import Langlands.GroupScheme.KottwitzStabilizationTopology
import Langlands.GroupScheme.KottwitzTraceZero

/-! # A trace decomposition implies norm stabilization -/

noncomputable section
universe u
namespace Langlands.GroupScheme
open KottwitzHilbert LocalField.FiniteExtension

/-- Count the binary norm pairs while passing through a trace decomposition. -/
theorem KottwitzHilbert.TraceDecomposition.stabilize {K V W : Type u} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {r : ℕ} {f : V → K} {g : W → K} (h : TraceDecomposition r f g) :
    ∀ [CharZero K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K],
      ∃ k : ℕ, (∃ z : ℤ, (r : ℤ) = k + 2 * z) ∧ LinearStabilization k f g := by
  induction h with
  | same f =>
    intro _ _ _ _
    exact ⟨0, ⟨0, by simp⟩, .isometry (.refl _ _) fun _ => rfl⟩
  | change _ a b ih =>
    intro _ _ _ _
    obtain ⟨k, hk, h⟩ := ih
    exact ⟨k, hk, h.reparam a b⟩
  | sum _ _ ih ih' =>
    intro _ _ _ _
    obtain ⟨k, ⟨z, hz⟩, h⟩ := ih
    obtain ⟨k', ⟨z', hz'⟩, h'⟩ := ih'
    exact ⟨k + k', ⟨z + z', by omega⟩, h.sum h'⟩
  | @transfer K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l hl ih =>
    intro _ _ _ _
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    let := normedField K L
    let := valuativeRel K L
    have := isLocalField K L
    obtain ⟨k, hk, h⟩ := ih
    exact ⟨k, hk, h.transfer l hl⟩
  | division K D V hd =>
    intro _ _ _ _
    exact traceZeroStabilization K D V hd

/-- The parity of the index of the trace decomposition is the parity of the number
of norm pairs needed for the stable isometry of filled diagonals. -/
theorem kottwitzTraceReduction : KottwitzTraceReductionStatement.{u} := by
  intro H K _ _ _ _ _ G _ hG hq q _
  obtain ⟨n, r, a, b, ha, hb, ⟨z, hz⟩, h⟩ := H G hG hq q
  obtain ⟨k, ⟨w, hw⟩, hs⟩ := h.stabilize
  exact ⟨n, k, a, b, ha, hb, ⟨w + z, by omega⟩,
    hs.continuous (.refl (Fin n → K)) (.refl (Fin n → K))⟩

end Langlands.GroupScheme
