import Langlands.Endoscopy.Weighted.InducedCenterProduct
import Langlands.Endoscopy.Weighted.PairedSplitting

/-! # Projected coroot lattices and the original centre conditions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection Multiplicative

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] {W : Type*} [AddCommGroup W]
  {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}

/-- Both the fixed-point and the coroot equations are integral character relations. -/
theorem original_center_eq (D : BasedDatum) (σ : Γ →* D.datum.Aut) (M : Set D.I) :
    (originalSystem D σ).center M = latticeAnnihilator (centerRelations D σ M) := by
  ext t
  rw [centerRelations, ← Submodule.span_union, mem_latticeAnnihilator_span]
  constructor
  · rintro ⟨h, h'⟩ _ (⟨g, y, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact (dualAction_eq_self_iff D (σ g) t).mp (h g) y
    · exact h' i hi
  · intro h
    exact ⟨fun g => (dualAction_eq_self_iff D (σ g) t).mpr (fun y => h _ (.inl ⟨g, y, rfl⟩)),
      fun i hi => h _ (.inr ⟨i, hi, rfl⟩)⟩

namespace CenterPresentation
variable {X : Type*} [AddCommGroup X] (P : CenterPresentation ι X W)

/-- Directness of the two projected lattices forces the intersection of
integral relations to equal the base relations, including torsion information. -/
theorem relations_inf {A B : ι} (hd : Disjoint (P.lattice A) (P.lattice B)) :
    P.relations A ⊓ P.relations B = P.relations ⊥ := by
  refine le_antisymm (fun x hx => P.faithful A ⟨?_, hx.1⟩) (le_inf (P.mono bot_le) (P.mono bot_le))
  have hy : P.q x ∈ P.lattice A ⊓ P.lattice B := ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
  rw [disjoint_iff.mp hd] at hy
  exact hy

theorem center_product {A B : ι} (hd : Disjoint (P.lattice A) (P.lattice B)) :
    P.center A ⊔ P.center B = P.center ⊥ := by
  unfold center
  rw [← latticeAnnihilator_inf, P.relations_inf hd]

/-- Projection of the integral relations of a monotone family of root sets. -/
def ofRoots (σ : Γ →* D.datum.Aut) (U : ι → Set D.I) (hm : Monotone U)
    (q : D.Y →+ W) (hk : ∀ H, q.ker ⊓ centerRelations D σ (U H) = centerRelations D σ (U ⊥)) :
    CenterPresentation ι D.Y W where
  relations H := centerRelations D σ (U H)
  mono := (centerRelations_mono D σ).comp hm
  q := q
  base := (hk ⊥).symm.le.trans inf_le_left
  faithful H := (hk H).le

theorem ofRoots_center (σ : Γ →* D.datum.Aut) (U : ι → Set D.I) (hm : Monotone U)
    (q : D.Y →+ W) (hk : ∀ H, q.ker ⊓ centerRelations D σ (U H) = centerRelations D σ (U ⊥))
    (L : ι) : (ofRoots σ U hm q hk).center L = (originalSystem D σ).center (U L) :=
  (original_center_eq D σ (U L)).symm

end CenterPresentation

namespace RootInduction.Cuts
variable [OrderTop ι] [Finite Γ] {E : RootInduction ρ σ S M} (C : E.Cuts ι)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : LeviSpaces ι V}

/-- Both the original and the induced centre conditions for splitting, from
lattice complementarity and adapted bases for the induced systems. -/
theorem centers_of_lattices (hc : C.Adapted) (P : CenterPresentation ι D.Y W)
    (hz : ∀ L, P.center L = C.Z L)
    (h : ∀ L A B, G.d L A B ≠ 0 → P.Complements L A B) : C.Centers G := by
  apply C.centers_of_adapted hc
  · intro L A B hd
    rw [← hz, ← hz, P.center_product (h L A B hd).1, hz, Z, C.base]
  · intro L A B hd
    obtain ⟨ha, hb, _⟩ := (G.d_ne_zero_iff L A B).mp hd
    have hf := (h L A B hd).2
    rw [← hz, ← hz, ← hz, P.center_index ha hb hf]
    exact hf.relIndex_ne_zero

end RootInduction.Cuts
end Langlands.Endoscopy.Weighted
