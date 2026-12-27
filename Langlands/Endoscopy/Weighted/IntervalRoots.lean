import Langlands.Endoscopy.Weighted.UnitHeightOrbit
import Langlands.Endoscopy.Weighted.IntervalIntegrals

/-! # Lifting the two lists of characters to the upper Levi -/

noncomputable section
open Classical Module Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open scoped RealInnerProductSpace
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Nonstandard GMFamily LogGerm OrbitalGerm Unramified Characters LeviRootRow
universe u v w s t x y m l₁ l₂ l₃

variable {Γ : Type*} [Group Γ] {D : BasedDatum.{0,x,y}} {σ : Γ →* D.datum.Aut}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)
  {M : Set D.I} {h : InvariantCut σ M} [FiniteDimensional ℝ V]
  {I : Type} [Fintype I] (b : Basis I ℤ (lattice e σ M))
  (hr : IsRootSet (relativeRoots e σ Set.univ)) {A : Tests.{u,v}}
  (P : (h.rootCoordinates e b hr).Row A)
  {K : Type} [Fintype K] (L : h.Interval) (c : Basis K ℤ (lattice e σ L.roots))
  (γ : Dist A) (H : h.Interval)

/-- The upper Levi keeps precisely the roots annihilating its center. -/
theorem mem_cut_relativeRoots (h : InvariantCut σ M) (r : ambient e σ) :
    r ∈ relativeRoots e σ M ↔ r ∈ relativeRoots e σ Set.univ ∧ r ∈ (inside e σ M)ᗮ := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro hr'
    refine ⟨?_, fun w hw => ?_⟩
    · obtain ⟨i, -, rfl⟩ := (mem_relativeRoots e).mp hr'
      exact (mem_relativeRoots e).mpr ⟨i, Set.mem_univ _, rfl⟩
    · rw [← centralSpace_relativeRoots] at hw
      exact mem_centralSpace_iff.mp hw r hr'
  · rintro ⟨ha, hb⟩
    obtain ⟨i, -, rfl⟩ := (mem_relativeRoots e).mp ha
    obtain ⟨v, hv, hz⟩ := h.exists_vector e
    let w : ambient e σ := ⟨v, ⟨by simp [geometricFlat, BasedDatum.roots], hv.2⟩⟩
    exact (mem_relativeRoots e).mpr ⟨i, (hz i).mpr ((inner_relativeRoot e i w).symm.trans
      (hb w hv)), rfl⟩

include hr in
theorem cut_rootSet (h : InvariantCut σ M) : IsRootSet (relativeRoots e σ M) := by
  refine ⟨fun hz => hr.1 ((h.mem_cut_relativeRoots e _).mp hz).1, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨ha, hpa⟩ := (h.mem_cut_relativeRoots e _).mp ha
    obtain ⟨hb, hpb⟩ := (h.mem_cut_relativeRoots e _).mp hb
    exact (h.mem_cut_relativeRoots e _).mpr ⟨hr.2.1 a ha b hb,
      Submodule.sub_mem _ hpb (Submodule.smul_mem _ _ hpa)⟩
  · exact fun a ha b hb => hr.2.2 a ((h.mem_cut_relativeRoots e _).mp ha).1 b
      ((h.mem_cut_relativeRoots e _).mp hb).1

/-- The root row at any upper endpoint, using the root set at the top. -/
def upperRow : LeviRootRow (h.fixedSpaces e) H := h.row e H (H.cut.cut_rootSet e hr)

section
attribute [-instance] Fintype.decidablePiFintype

private theorem lift_char (i : P.InLevi γ H) :
    ∃ a ∈ H.roots, P.chars γ H i = b.repr (image e σ M (D.datum.root a)) := by
  have hm : P.chars γ H i ∈ (h.rootCoordinates e b hr).characters := P.mem γ i.val
  obtain ⟨r, hr', he⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hm).2
  have hv : (h.rootCoordinates e b hr).vec (P.chars γ H i) ∈ (h.fixedSpaces e).relative H := i.prop
  rw [← he, LeviRootCoordinates.vec, (h.rootCoordinates e b hr).restrict r hr'] at hv
  have hu : r ∈ relativeRoots e σ H.roots := by
    refine (H.cut.mem_cut_relativeRoots e r).mpr ⟨hr', ?_⟩
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro w hw
    have hw' : w ∈ (h.fixedSpaces e).flat ⊥ := (h.fixedSpaces e).antitone bot_le
      (show w ∈ (h.fixedSpaces e).flat H from hw)
    exact (inner_restrictedRoot hw').symm.trans ((Submodule.mem_orthogonal' _ _).mp hv.2 w hw)
  obtain ⟨a, ha, rfl⟩ := (mem_relativeRoots e).mp hu
  exact ⟨a, ha, he.symm.trans (label_relativeRoot e b a)⟩

end

/-- Lift all the directions of a single interval by absolute roots in `H`. -/
def intervalRootList {Ω : Type} (χ : Ω → K → ℤ)
    (lifts : ∀ i, ∃ a ∈ H.roots, χ i = c.repr (image e σ L.roots (D.datum.root a)))
    (allowed : ∀ i, combine e c (fun k => (χ i k : ℝ)) ≠ 0 →
      χ i ∈ (L.cut.rootCoordinates e c hr).characters) :
    (upperRow e hr H).RootList L (L.cut.rootCoordinates e c hr).characters
      (fun i => combine e c (fun k => (χ i k : ℝ))) χ where
  α i := relativeRoot e σ (lifts i).choose
  mem i := (mem_relativeRoots e (S := H.roots)).mpr ⟨_, (lifts i).choose_spec.1, rfl⟩
  projects i := by
    change combine e c (fun k => (χ i k : ℝ)) = (restrictedRoot (inside e σ L.roots)
      (relativeRoot e σ (lifts i).choose) : ambient e σ)
    conv_lhs => rw [(lifts i).choose_spec.2, combine_repr]
    rw [projected e]
  vector := combine e c
  coords _ := rfl
  allowed := allowed

def originalRootList : (upperRow e hr H).RootList ⊥ (h.rootCoordinates e b hr).characters
    ((h.rootCoordinates e b hr).vec ∘ P.chars γ H) (P.chars γ H) :=
  intervalRootList e hr (⊥ : h.Interval) b H (P.chars γ H) (lift_char e b hr P γ H)
    (fun i _ => P.mem γ i.val)

/-- Choose a lift even for a zero restriction. The nonzero restrictions are
characters of the smaller center. -/
def inducedRootList : (upperRow e hr H).RootList L (L.cut.rootCoordinates e c hr).characters
    (fun j : restrictedList e b hr P L c γ H => combine e c (fun i => (j.val i : ℝ)))
    Subtype.val := by
  refine intervalRootList e hr L c H _ ?_ ?_
  · rintro ⟨j, hj⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨a, ha, he⟩ := lift_char e b hr P γ H i
    refine ⟨a, ha, ?_⟩
    change pullChar (matrix e L b c) (P.chars γ H i) = _
    rw [he, pull_image]
  · rintro ⟨j, hj⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
    exact pull_mem e L b c hr (P.mem γ i.val)

end Langlands.Endoscopy.Weighted.InvariantCut
