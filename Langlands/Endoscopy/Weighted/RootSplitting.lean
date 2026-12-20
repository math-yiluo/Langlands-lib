import Langlands.Endoscopy.Weighted.EndoscopicSplitting
import Langlands.Endoscopy.Weighted.InducedDiagram

/-! # Levi cuts of an endoscopic root induction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction
open Nonstandard CentralProjection Multiplicative

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : LeviSpaces ι V} {E : RootInduction ρ σ S M}

/-- Original root sets along the interval from the Levi to the ambient group. -/
structure Cuts (E : RootInduction ρ σ S M) (ι : Type*) [PartialOrder ι] [OrderBot ι] [OrderTop ι] where
  roots : ι → Set D.I
  mono : Monotone roots
  base : roots ⊥ = M
  full : roots ⊤ = Set.univ

namespace Cuts
variable (C : E.Cuts ι)

theorem contains (L : ι) : M ⊆ C.roots L := by
  exact C.base.symm.subset.trans (C.mono bot_le)

def Z (L : ι) := (originalSystem D σ).center (C.roots L)

theorem antitone : Antitone C.Z := fun _ _ h _ hz =>
  ⟨hz.1, fun i hi => hz.2 i (C.mono h hi)⟩

theorem below (L : ι) : C.Z L ≤ (originalSystem D σ).center M :=
  fun _ hz => ⟨hz.1, fun i hi => hz.2 i (C.contains L hi)⟩

/-- The roots are cut on the original side, the stable recursion uses the twist. -/
def face (L : ι) : LeviFace (originalSystem D ρ) S where
  roots := ⟨C.roots L, E.subset.trans (C.contains L)⟩
  Z := C.Z L
  le := fun _ hz => ⟨(E.center_le (C.below L hz)).1, hz.2⟩

/-- The elliptic centralizers in this Levi of points in the original coset. -/
def initial (L : ι) : Set (Node S) := {R |
  (C.Z L).relIndex ((originalSystem D ρ).center R.val) ≠ 0 ∧
    ∃ z : (originalSystem D σ).center M,
      R.val = {i | i ∈ C.roots L ∧ (E.κ * z.val) (ofAdd (D.datum.coroot i)) = 1}}

/-- Include exactly the initial systems and their proper elliptic descendants. -/
def Admits (L : ι) : Node S → Prop := (rootTower ρ S).Reachable (C.initial L)

theorem elliptic {L : ι} {R : Node S} (h : C.Admits L R) :
    (C.Z L).relIndex ((originalSystem D ρ).center R.val) ≠ 0 := by
  induction h with
  | initial h => exact h.1
  | step _ q ih => exact Subgroup.relIndex_ne_zero_trans ih q.val.property

theorem le_center {L : ι} {R : Node S} (h : C.Admits L R) :
    C.Z L ≤ (originalSystem D ρ).center R.val := by
  induction h with
  | initial h =>
    obtain ⟨_, z, hz⟩ := h
    rw [hz]
    exact fun _ hx => ⟨(E.center_le (C.below L hx)).1, fun i hi => hx.2 i hi.1⟩
  | step _ _ ih => exact fun _ hx => ⟨(ih hx).1, fun i hi => (ih hx).2 i hi.1⟩

theorem inter {L : ι} {R : Node S} (h : C.Admits L R) : R.val ∩ M = S := by
  induction h with
  | @initial R h =>
    obtain ⟨_, z, hz⟩ := h
    refine Set.Subset.antisymm (fun i hi => (E.roots i).mpr ⟨hi.2, ?_⟩)
      (Set.subset_inter R.property E.subset)
    have he := (show i ∈ {i | i ∈ C.roots L ∧ (E.κ * z.val) (ofAdd (D.datum.coroot i)) = 1}
      from hz ▸ hi.1).2
    have h1 : z.val (ofAdd (D.datum.coroot i)) = 1 := z.property.2 i hi.2
    rwa [MonoidHom.mul_apply, h1, mul_one] at he
  | @step R _ q ih =>
    exact Set.Subset.antisymm
      (fun _ hi => ih ▸ (show _ ∈ R.val ∩ M from ⟨hi.1.1, hi.2⟩))
      (Set.subset_inter ((rootTower ρ S).child R q).property E.subset)

theorem initial_top : C.initial ⊤ = E.starts := by
  ext R
  constructor
  · rintro ⟨he, z, hz⟩
    let q : E.parameters.Lift := ⟨QuotientGroup.mk (E.κ * z.val), z, rfl⟩
    have eq : E.node q = R := by
      apply Subtype.ext
      rw [E.node_of_mk q _ (show QuotientGroup.mk (E.κ * z.val) = q.val from rfl), hz, C.full]
      simp
    have ht : E.lifts.G = C.Z ⊤ := by unfold Z; rw [C.full]; rfl
    refine ⟨⟨q, ?_⟩, eq⟩
    change E.lifts.G.relIndex ((originalSystem D ρ).center (E.node q).val) ≠ 0
    rwa [eq, ht]
  · rintro ⟨q, rfl⟩
    refine ⟨?_, q.val.property.choose, ?_⟩
    · unfold Z
      rw [C.full]
      exact q.property
    · rw [C.full]
      change {i | E.rep q.val (ofAdd (D.datum.coroot i)) = 1} =
        {i | i ∈ Set.univ ∧ E.rep q.val (ofAdd (D.datum.coroot i)) = 1}
      simp

theorem admits_top : C.Admits ⊤ = (rootTower ρ S).Reachable E.starts := by
  rw [Admits, C.initial_top]

/-- Conditions on the original fixed centres and the induced products at
complementary pairs. The induced intersection index will be finite as well. -/
structure Centers (G : LeviSpaces ι V) : Prop where
  product : ∀ L A B, G.d L A B ≠ 0 → C.Z A ⊔ C.Z B = (originalSystem D σ).center M
  finite : ∀ L A B, G.d L A B ≠ 0 → (C.Z L).relIndex (C.Z A ⊓ C.Z B) ≠ 0
  induced : ∀ L R, C.Admits L R → ∀ A B, G.d L A B ≠ 0 →
    (C.face A).Present R → (C.face B).Present R →
    (C.face A).Zcut R ⊔ (C.face B).Zcut R = (originalSystem D ρ).center S

namespace Centers
variable {C} (H : C.Centers G)

include H in
theorem complementary (L : ι) (R : Node S) (hr : C.Admits L R) (A B : ι)
    (hd : G.d L A B ≠ 0) (ha : (C.face A).Present R) (hb : (C.face B).Present R) :
    (C.face A).Complementary (C.face B) R := by
  refine ⟨H.induced L R hr A B hd ha hb, ?_⟩
  have hle := C.le_center hr
  apply mt (Subgroup.relIndex_eq_zero_of_le_left hle)
  apply Subgroup.relIndex_ne_zero_trans (H.finite L A B hd)
  exact Subgroup.relIndex_inf_ne_zero
    (mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_left) ha)
    (mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_right) hb)

/-- Stable recursion on the actual induced subsystems inside the interval. -/
def rows : StableRows G (originalSystem D ρ) S where
  face := C.face
  admits := C.Admits
  closed := fun _ _ hr q => hr.step q
  complementary := H.complementary

/-- All translates of the inducing point by the original fixed Levi centre. -/
def coset : LeviCoset H.rows where
  Y := (originalSystem D σ).center M
  s := E.κ
  mem := ⟨E.fixed, fun i hi => ((E.roots i).mp hi).2⟩
  le := E.center_le
  elliptic := E.elliptic
  below := C.below
  antitone := C.antitone
  mono := fun h => C.mono h
  product := H.product
  finite := H.finite

theorem admitted : H.coset.Admitted := by
  intro L q
  exact .initial ⟨q.property, q.val.property.choose, rfl⟩

end Centers
end Cuts
end Langlands.Endoscopy.Weighted.RootInduction
