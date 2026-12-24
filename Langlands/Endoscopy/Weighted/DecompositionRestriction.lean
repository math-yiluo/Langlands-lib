import Langlands.Endoscopy.Weighted.ChamberRestriction
import Langlands.Endoscopy.Weighted.RootLeviLine

/-! # Chamber restriction along a homomorphism of monodromy groups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard GMFamily Classical Submodule
open scoped RealInnerProductSpace
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum} {Γ Δ : Type*} [Group Γ] [Group Δ] {σ : Γ →* D.datum.Aut}
  {M : Set D.I} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

theorem InvariantCut.along (h : InvariantCut σ M) (f : Δ →* Γ) :
    InvariantCut (σ.comp f) M := by
  obtain ⟨z, hz, hm⟩ := h
  exact ⟨z, fun g => hz (f g), hm⟩

theorem LeviDirections.along (hd : LeviDirections σ M) (f : Δ →* Γ) :
    LeviDirections (σ.comp f) M := by
  obtain ⟨y, hy, hm⟩ := hd.2
  exact ⟨hd.cut.along f, y, fun g => hy (f g), hm⟩

theorem InvariantFrame.along (he : InvariantFrame σ e) (f : Δ →* Γ) :
    InvariantFrame (σ.comp f) e := ⟨he.weyl, fun g => he.galois (f g)⟩

namespace InvariantCut
variable (e : V ≃ₗ[ℝ] RealCocharacters D) (f : Δ →* Γ)

theorem fixedFlat_le_along (σ : Γ →* D.datum.Aut) (M : Set D.I) :
    fixedFlat e σ M ≤ fixedFlat e (σ.comp f) M :=
  fun _ hv => ⟨hv.1, fun g => hv.2 (f g)⟩

/-- A direction fixed globally is also fixed at the place. -/
def localDirection (σ : Γ →* D.datum.Aut) (M : Set D.I) :
    inside e σ M →ₗ[ℝ] inside e (σ.comp f) M where
  toFun x := ⟨⟨x.val.val, fixedFlat_le_along e f σ ∅ x.val.property⟩,
    fixedFlat_le_along e f σ M x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional ℝ V]

/-- Project to the global Levi flat in the common real frame. -/
def globalHeight (σ : Γ →* D.datum.Aut) (M : Set D.I) :
    inside e (σ.comp f) M →ₗ[ℝ] inside e σ M where
  toFun y :=
    let v := (fixedFlat e σ M).starProjection y.val.val
    have hv : v ∈ fixedFlat e σ M := starProjection_apply_mem _ _
    ⟨⟨v, ⟨by simp [geometricFlat, BasedDatum.roots], hv.2⟩⟩, hv⟩
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add _ _ _))
  map_smul' _ _ := Subtype.ext (Subtype.ext (map_smul _ _ _))

theorem inner_globalHeight (x : inside e σ M) (y : inside e (σ.comp f) M) :
    ⟪x, globalHeight e f σ M y⟫ = ⟪localDirection e f σ M x, y⟫ := by
  have h := (fixedFlat e σ M).sub_starProjection_mem_orthogonal y.val.val
  have hh := (mem_orthogonal _ _).mp h x.val.val x.property
  rw [inner_sub_right, sub_eq_zero] at hh
  exact hh.symm

/-- Local relative roots whose absolute indices are positive globally. -/
def localChamber (P : Finset (ambient e σ)) : Finset (ambient e (σ.comp f)) :=
  (Set.toFinite {i | relativeRoot e σ i ∈ P}).toFinset.image (relativeRoot e (σ.comp f))

theorem mem_localChamber {P : Finset (ambient e σ)} {r : ambient e (σ.comp f)} :
    r ∈ localChamber e f P ↔ ∃ i, relativeRoot e σ i ∈ P ∧ relativeRoot e (σ.comp f) i = r := by
  simp [localChamber]

theorem localChamber_posSet (x : inside e σ M) :
    localChamber e f (posSet (relativeRoots e σ Set.univ) x.val) =
      posSet (relativeRoots e (σ.comp f) Set.univ) (localDirection e f σ M x).val := by
  ext r
  rw [mem_localChamber, mem_posSet_iff, mem_relativeRoots]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hp := (mem_posSet_iff.mp hi).2
    rw [inner_relativeRoot] at hp ⊢
    exact ⟨⟨i, Set.mem_univ _, rfl⟩, hp⟩
  · rintro ⟨⟨i, _, rfl⟩, hp⟩
    refine ⟨i, mem_posSet_iff.mpr ⟨(mem_relativeRoots e).mpr ⟨i, Set.mem_univ _, rfl⟩, ?_⟩, rfl⟩
    rw [inner_relativeRoot] at hp ⊢
    exact hp

variable (h : InvariantCut σ M)

include h in
theorem regular_localDirection (x : inside e σ M)
    (hx : IsRegular (relativeRoots e σ Set.univ) (inside e σ M) x.val) :
    IsRegular (relativeRoots e (σ.comp f) Set.univ) (inside e (σ.comp f) M)
      (localDirection e f σ M x).val := by
  refine ⟨(localDirection e f σ M x).property, ?_⟩
  intro r hr hn
  obtain ⟨i, _, rfl⟩ := (mem_relativeRoots e).mp hr
  rw [inner_relativeRoot]
  change e x.val.val _ ≠ 0
  rw [← inner_relativeRoot e i x.val]
  apply hx.2 _ ((mem_relativeRoots e).mpr ⟨i, Set.mem_univ _, rfl⟩)
  intro hz
  obtain ⟨v, hv, he⟩ := h.exists_vector e
  let w : ambient e σ := ⟨v, ⟨by simp [geometricFlat, BasedDatum.roots], hv.2⟩⟩
  have hi := (restrictedRoot_eq_zero_iff_forall_inner _ _).mp hz w hv
  rw [inner_relativeRoot] at hi
  have him := (he i).mpr hi
  apply hn
  rw [restrictedRoot_eq_zero_iff_forall_inner]
  intro u hu
  rw [inner_relativeRoot]
  exact (show u.val ∈ fixedFlat e (σ.comp f) M from hu).1 _ ⟨i, him, rfl⟩

/-- The local family of heights is indexed by the action through `f`. -/
def decompositionRestriction : ChamberRestriction (relativeRoots e σ Set.univ) (inside e σ M)
    (relativeRoots e (σ.comp f) Set.univ) (inside e (σ.comp f) M) where
  incl := localDirection e f σ M
  project := globalHeight e f σ M
  pairing := inner_globalHeight e f
  chamber := localChamber e f
  mem P hp := by
    obtain ⟨p, hreg, rfl⟩ := mem_parabolics_iff.mp hp
    let x : inside e σ M := ⟨p, hreg.1⟩
    exact mem_parabolics_iff.mpr ⟨_, h.regular_localDirection e f x hreg,
      localChamber_posSet e f x⟩
  above x P _ hx := by
    rw [← localChamber_posSet]
    intro r hr
    obtain ⟨i, hi, rfl⟩ := (mem_localChamber e f).mp hr
    exact (mem_localChamber e f).mpr ⟨i, hx hi, rfl⟩

/-- The coroot vector projected to the fixed Levi space, as a height. -/
def corootHeight (i : D.I) : inside e σ M :=
  ⟨h.corootPoint e i, starProjection_apply_mem (fixedFlat e σ M) _⟩

theorem project_corootHeight (i : D.I) :
    (h.decompositionRestriction e f).project ((h.along f).corootHeight e i) =
      h.corootHeight e i := by
  apply Subtype.ext
  apply Subtype.ext
  exact DFunLike.congr_fun (starProjection_comp_starProjection_of_le
    (fixedFlat_le_along e f σ M)) (InvariantFrame.vector e (D.datum.coroot i))

end InvariantCut
end Langlands.Endoscopy.Weighted
