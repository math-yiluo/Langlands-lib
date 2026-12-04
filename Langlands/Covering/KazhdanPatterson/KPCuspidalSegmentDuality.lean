import Langlands.Covering.KazhdanPatterson.KPCuspidalAdmissibility
import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalDuality
import Langlands.Covering.KazhdanPatterson.KPReducibilityExponentDuality

/-! # The contragredient of a cuspidal segment -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "σ" => (fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

/-- The irreducible quasicuspidal base of a cuspidal segment is admissible. -/
theorem KPCuspidalSegment.base_isAdmissible (Δ : KPCuspidalSegment.{u, v} hn hA K H c D ε) :
    letI := (D Δ.val.rank).topology
    Δ.val.base.obj.IsAdmissible := by
  let _ : TopologicalSpace (σ Δ.val.rank).Extension := (D Δ.val.rank).topology
  exact isAdmissible_of_isKPQuasicuspidal (σ Δ.val.rank) (D Δ.val.rank) hn Δ.val.rank_pos
    Δ.val.base.obj Δ.property.1.1 Δ.property.1.2

/-- The reversed interval based at the smooth dual is a cuspidal segment, with the same
positive reducibility exponent and the inverse coefficient character. -/
def KPCuspidalSegment.contragredient (Δ : KPCuspidalSegment.{u, v} hn hA K H c D ε) :
    KPCuspidalSegment.{u, v} hn hA K H c D ε.inverse := by
  let r := Δ.val.rank
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  let _ : IsTopologicalGroup (σ r).Extension := (D r).isTopologicalGroup
  have ha := Δ.base_isAdmissible
  refine ⟨Δ.val.contragredient, ⟨?_, ?_⟩, ?_⟩
  · exact (SmoothRep.isIrreducible_contragredient_iff
      (kpCover_compactOpenCofinal (σ r) (D r)) Δ.val.base.obj ha).mpr Δ.property.1.1
  · exact IsKPQuasicuspidal.contragredient (σ r) (D r) hn Δ.val.base.obj ha Δ.property.1.2
  · exact IsKPReducibilityExponent.contragredient hn hA K H c D ε Δ.val.rank_pos
      Δ.val.base Δ.property.2 ha Δ.property.1.1

@[simp]
theorem KPCuspidalSegment.contragredient_val (Δ : KPCuspidalSegment.{u, v} hn hA K H c D ε) :
    Δ.contragredient.val = Δ.val.contragredient := rfl

end Langlands.KazhdanPatterson
