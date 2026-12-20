import Langlands.Endoscopy.CoTempered.RationalRealization
import Langlands.Endoscopy.Classification.LocalAubertInvolution

/-! # Comparison with the rational Aubert relation on packet models -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.RationalRealization
open Langlands.Endoscopy.Classification SmoothRep SmoothRep.FiniteLengthGrothendieckGroup
open scoped CategoryTheory.MonObj
universe u v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LocalGroup.{u}}
    (D : RationalRealization F L.X) (hc : ∀ x, x ∈ L.identity)

/-- The connected duality on the label set of the concrete packet group. -/
def packetModels (hc : ∀ x, x ∈ L.identity) : LocalGroup.AubertModels.{u,max (u+1) v} L :=
  D.chart.atGroup D.equiv hc

theorem classMap_model (π : L.Irr.{u,max (u+1) v}) (hπ : (L.model π).HasFiniteLength) :
    D.classMap (ofRepresentation (L.model π) hπ) = D.chart.pointClass D.equiv π :=
  pullback_ofRepresentation D.equiv (L.model π) hπ _

theorem isAubertDual_model_iff (π σ : L.Irr.{u,max (u+1) v}) :
    D.IsAubertDual (L.model π) (L.model σ) ↔ (D.packetModels hc).dual π = σ := by
  rw [packetModels, D.chart.atGroup_dual_iff D.equiv hc π σ]
  constructor
  · rintro ⟨I, hI, hπ, hσ, h⟩
    rw [D.classMap_model π hπ, D.classMap_model σ hσ] at h
    exact ⟨I, hI, h⟩
  · rintro ⟨I, hI, h⟩
    refine ⟨I, hI, LocalGroup.ConnectedSystem.length π, LocalGroup.ConnectedSystem.length σ, ?_⟩
    rw [D.classMap_model π, D.classMap_model σ]
    exact h

theorem isAubertDual_model (π : L.Irr.{u,max (u+1) v}) :
    D.IsAubertDual (L.model π) (L.model ((D.packetModels hc).dual π)) :=
  (D.isAubertDual_model_iff hc _ _).mpr rfl

end Langlands.Endoscopy.CoTempered.RationalRealization
