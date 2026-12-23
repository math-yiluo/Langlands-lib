import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootDirections

/-! # Reduction to crossings with identity representative -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Set

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.CompactLabel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R}

local notation "I" => CompactLabel S

/-- A label with the original split part and representative one. -/
def chamber (X : S.splitPart) : I := ⟨_, chamberLift S X, R.maximalCompact.one_mem⟩

theorem chamber_ratio_rep (X Y : S.splitPart) :
    ((chamber X).lift.ratio (chamber Y).lift).rep = 1 := by
  change (1 : G) * 1⁻¹ = 1
  simp

theorem exists_chamber (i : I) : ∃ X, (labeling S).pos (chamber X) = (labeling S).pos i :=
  exists_chamberLift ((labeling S).chamber i)

private theorem move_left {i j : I} (h : (labeling S).pos i = (labeling S).pos j) (k : I) :
    (labeling S).Between i j k := fun _ h' => h ▸ h'.1

private theorem move_right {j k : I} (h : (labeling S).pos j = (labeling S).pos k) (i : I) :
    (labeling S).Between i j k := fun _ h' => h.symm ▸ h'.2

private theorem move_adjacent {i j l m : I} (h : (labeling S).Adjacent i j)
    (hl : (labeling S).pos l = (labeling S).pos i) (hm : (labeling S).pos m = (labeling S).pos j) :
    (labeling S).Adjacent l m := by
  unfold RootArrangement.Labeling.Adjacent
  rw [hl, hm]
  exact h

/-- An existence property closed under length-additive composition
only needs equal-chamber cases and crossings with representative one. -/
theorem induction (D : I → I → Prop)
    (same : ∀ i j, (labeling S).pos i = (labeling S).pos j → D i j)
    (wall : ∀ X Y, (labeling S).Adjacent (chamber X) (chamber Y) → D (chamber X) (chamber Y))
    (join : ∀ i j k, (labeling S).Between i j k → D i j → D j k → D i k) (i j : I) : D i j := by
  have adjacent (l m : I) (h : (labeling S).Adjacent l m) : D l m := by
    obtain ⟨X, hx⟩ := l.exists_chamber
    obtain ⟨Y, hy⟩ := m.exists_chamber
    exact join l (chamber X) m (move_left hx.symm m) (same _ _ hx.symm)
      (join (chamber X) (chamber Y) m (move_right hy _) (wall X Y (move_adjacent h hx hy))
        (same _ _ hy))
  let P := fun U => ∃ l, (labeling S).pos l = U ∧ D i l
  have init : P ((labeling S).pos i) := ⟨i, rfl, same i i rfl⟩
  have step : ∀ U, S.rootDirections.Chamber U → (labeling S).pos i ∩ (labeling S).pos j ⊆ U →
      U ⊆ (labeling S).pos i ∪ (labeling S).pos j →
      ∀ a ∈ (labeling S).pos i, a ∉ (labeling S).pos j → a ∈ U →
        RootArrangement.Wall U a → P U → P (RootArrangement.cross U a) := by
    rintro _ _ _ _ a hai _ ha hw ⟨l, rfl, hl⟩
    obtain ⟨m, hm⟩ := (labeling S).neighbor l a ha hw
    refine ⟨m, hm, join i l m ?_ hl (adjacent l m ⟨a, ha, hw, hm⟩)⟩
    rintro b ⟨hbi, hbm⟩
    rw [hm] at hbm
    rcases hbm with rfl | hbl
    · have hi := (labeling S).chamber i
      exact False.elim ((hi.neg_mem (hi.subset hai)).mp hbi hai)
    · exact hbl.1
  obtain ⟨l, hl, hd⟩ := ((labeling S).chamber i).gallery ((labeling S).chamber j) P init step
  exact join i l j (move_right hl i) hd (same _ _ hl)

/-- Remove the changes of labels on both ends of a wall crossing by
length-additive multiplication. -/
theorem adjacent_inverse {E : I → Type d} (A : ∀ i j, E i → E j)
    (hadd : ∀ i j k, (labeling S).Between i j k → ∀ F, A j k (A i j F) = A i k F)
    (hid : ∀ i F, A i i F = F)
    (hwall : ∀ X Y, (labeling S).Adjacent (chamber X) (chamber Y) →
      ∀ F, A (chamber X) (chamber Y) (A (chamber Y) (chamber X) F) = F)
    (i j : I) (h : (labeling S).Adjacent i j) (F : E j) : A i j (A j i F) = F := by
  obtain ⟨X, hx⟩ := i.exists_chamber
  obtain ⟨Y, hy⟩ := j.exists_chamber
  rw [← hadd j (chamber X) i (move_right hx j), ← hadd j (chamber Y) (chamber X)
    (move_left hy.symm _), hadd (chamber X) i j (move_left hx _),
    ← hadd (chamber X) (chamber Y) j (move_right hy _),
    hwall X Y (move_adjacent h hx hy), hadd j (chamber Y) j (move_right hy j), hid]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.CompactLabel
