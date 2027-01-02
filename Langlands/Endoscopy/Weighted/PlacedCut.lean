import Langlands.Endoscopy.Weighted.DiagramLeviLifts
import Langlands.Endoscopy.Weighted.DualTorusPlacementProof

/-! # Fixed centers of placed Levis in the coordinates of a cut -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection LocalDuality ToralMonodromy Multiplicative

variable {D H D' E A B : BasedDatum.{0,0,0}} {Ω : Type} [Group Ω]
    {Γ Γ' : Type*} [Group Γ] {σ : Γ →* H.datum.Aut}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace PlacedDual

/-- The characters of a placed dual torus in the cocharacter coordinates
of a Levi with roots `M`. The map `π` puts it in the ambient dual torus. -/
structure CutCoordinates (L : PlacedDual D Ω) (H : BasedDatum.{0,0,0}) (M : Set H.I)
    (π : D.Y →+ H.Y) where
  e : H.Y ≃+ L.datum.Y
  restrict : ∀ y, e (π y) = L.placement.characters y
  coroots : e '' (H.datum.coroot '' M) = Set.range L.datum.datum.coroot

namespace CutCoordinates
variable {L : PlacedDual D Ω} {M : Set H.I} {π : D.Y →+ H.Y}
    (C : L.CutCoordinates H M π)

/-- The two actions agree modulo the integral coroot lattice of the Levi. -/
def Matches (a : H.datum.Aut) (g : Ω) : Prop :=
  ∀ y, C.e (a.coweightEquiv y) - (L.action g).val.coweightEquiv (C.e y) ∈
    L.datum.datum.corootSpan ℤ

/-- Every pinned action lifts into the given image. Matched automorphisms
and the specified extra elements generate a group containing that image. -/
structure Generates (σ : Γ →* H.datum.Aut) (extra : Set H.datum.Aut) : Prop where
  lift : ∀ g, ∃ a ∈ σ.range, C.Matches a g
  contains : extra ⊆ σ.range
  generate : σ.range ≤ Subgroup.closure ({a | ∃ g, C.Matches a g} ∪ extra)

def transport : DualTorus L.datum →* DualTorus H := dualProjection C.e.toAddMonoidHom

theorem transport_surjective : Function.Surjective C.transport := by
  intro z
  refine ⟨z.comp C.e.symm.toAddMonoidHom.toMultiplicative, MonoidHom.ext fun y => ?_⟩
  change z (ofAdd (C.e.symm (C.e y.toAdd))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

theorem project_transport (t : DualTorus L.datum) :
    dualProjection (D := H) (E := D) π (C.transport t) = L.placement.onTorus t := by
  apply MonoidHom.ext
  intro y
  change t (ofAdd (C.e (π y.toAdd))) = t (ofAdd (L.placement.characters y.toAdd))
  rw [C.restrict]

theorem central_iff (t : DualTorus L.datum) :
    t ∈ dualCentre L.datum ↔ ∀ i ∈ M, C.transport t (ofAdd (H.datum.coroot i)) = 1 := by
  constructor
  · intro ht i hi
    have h : C.e (H.datum.coroot i) ∈ Set.range L.datum.datum.coroot :=
      C.coroots ▸ Set.mem_image_of_mem C.e (Set.mem_image_of_mem H.datum.coroot hi)
    obtain ⟨j, hj⟩ := h
    change t (ofAdd (C.e (H.datum.coroot i))) = 1
    rw [← hj]
    exact ht j
  · intro h j
    have hj : L.datum.datum.coroot j ∈ C.e '' (H.datum.coroot '' M) := by
      rw [C.coroots]
      exact Set.mem_range_self j
    obtain ⟨_, ⟨i, hi, rfl⟩, he⟩ := hj
    rw [← he]
    exact h i hi

variable {C} {extra : Set H.datum.Aut}

theorem Matches.fixed_iff {a : H.datum.Aut} {g : Ω} (h : C.Matches a g)
    {t : DualTorus L.datum} (ht : t ∈ dualCentre L.datum) :
    a ∈ dualStabilizer (C.transport t) ↔ dualAction L.datum (L.action g).val t = t := by
  have he (y : H.Y) := dualCentre_eq_of_sub_mem ht (h y)
  constructor
  · intro ha
    apply MonoidHom.ext
    intro z
    obtain ⟨y, hy⟩ := C.e.surjective z.toAdd
    rw [← ofAdd_toAdd z, ← hy, dualAction_apply, ← he]
    exact DFunLike.congr_fun (show dualAction H a (C.transport t) = C.transport t from ha) (ofAdd y)
  · intro hg
    change dualAction H a (C.transport t) = C.transport t
    apply MonoidHom.ext
    intro y
    exact (he y.toAdd).trans (DFunLike.congr_fun hg (ofAdd (C.e y.toAdd)))

theorem Generates.mem_center_iff (h : C.Generates σ extra) (z : DualTorus H) :
    z ∈ (originalSystem H σ).center M ↔
      z ∈ (pinnedFixedCentre L.datum L.action).map C.transport ∧ extra ⊆ dualStabilizer z := by
  constructor
  · rintro ⟨hz, hc⟩
    have hs := (mem_fixed_iff_range σ z).mp hz
    refine ⟨?_, fun _ ha => hs (h.contains ha)⟩
    obtain ⟨t, rfl⟩ := C.transport_surjective z
    have ht := (C.central_iff t).mpr hc
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    intro g
    obtain ⟨a, ha, hm⟩ := h.lift g
    exact (hm.fixed_iff ht).mp (hs ha)
  · rintro ⟨⟨t, ⟨ht, hf⟩, rfl⟩, he⟩
    refine ⟨(mem_fixed_iff_range σ _).mpr (h.generate.trans ((Subgroup.closure_le _).mpr ?_)),
      (C.central_iff t).mp ht⟩
    rintro a (⟨g, hg⟩ | ha)
    · exact (hg.fixed_iff ht).mpr (hf g)
    · exact he ha

theorem Generates.target (h : C.Generates σ ∅) :
    L.fixed = ((originalSystem H σ).center M).map (dualProjection (D := H) (E := D) π) := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨C.transport t, (h.mem_center_iff _).mpr ⟨⟨t, ht, rfl⟩, Set.empty_subset _⟩,
      C.project_transport t⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨⟨t, ht, rfl⟩, -⟩ := (h.mem_center_iff v).mp hv
    exact ⟨t, ht, (C.project_transport t).symm⟩

theorem Generates.source {M : Set D.I} {σ : Γ →* D.datum.Aut}
    {C : L.CutCoordinates D M (AddMonoidHom.id _)} {θ : basedAutomorphisms D.datum D.base}
    (h : C.Generates σ {θ.val}) :
    L.fixed ⊓ twistFixed D θ = (originalSystem D σ).center M := by
  have he : C.transport = L.placement.onTorus := MonoidHom.ext fun t => C.project_transport t
  ext z
  rw [h.mem_center_iff, he, Set.singleton_subset_iff]
  rfl

end CutCoordinates
end PlacedDual

namespace DiagramTorusMaps
variable [Group Γ'] {T : DiagramTorusMaps D D' E A B} {M : Set D.I} {M' : Set D'.I}
    {σ : Γ →* D.datum.Aut} {σ' : Γ' →* D'.datum.Aut}
    {X : EndoscopicLifts (DualTorus D)} {P : PlacedInduction D Ω X}

/-- Recover the placement hypotheses from the placed induction and the two
cocharacter identifications with their action comparisons. -/
theorem LeviPlacement.of_induction (hP : P.Twisted) (ht : T.θ = P.θ.val)
    {C : P.M.CutCoordinates D M (AddMonoidHom.id _)} {C' : P.M'.CutCoordinates D' M' T.π}
    (h : C.Generates σ {T.θ}) (h' : C'.Generates σ' ∅) :
    T.LeviPlacement σ σ' M M' P.M P.M' := by
  have hb : T.θ ∈ basedAutomorphisms D.datum D.base := ht.symm ▸ P.θ.property
  have eq : (⟨T.θ, hb⟩ : basedAutomorphisms D.datum D.base) = P.θ := Subtype.ext ht
  refine ⟨PlacedDual.liesIn_of_isInduced P.initial, hP.actionM, hb, ?_, ?_, h'.target⟩
  · rw [eq, hP.torusM]
  · exact h.source (θ := ⟨T.θ, hb⟩)

end DiagramTorusMaps
end Langlands.Endoscopy.Weighted
