import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallExpansion
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallMixed
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayMultiplicity

/-! # Counting real coordinates in an expansion of graded positions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open Langlands.LocalFactor.Archimedean RealSwapGamma Module
open scoped NNReal

namespace ArchimedeanFactors

def WallBlock.coordinates : WallBlock → ℕ
  | .real _ _ _ X => realRank X.blocks
  | .complex _ _ _ X => 2 * X.blocks.length

/-- Real dimension, counting each occurrence independently of its grade. -/
def WallSpectrum.coordinates (D : WallSpectrum) : ℕ :=
  (D.terms.map fun t => t.2.coordinates).sum

theorem WallSpectrum.coordinates_standard (D : WallSpectrum) : D.standard.coordinates = D.coordinates := by
  unfold coordinates standard
  rw [List.map_map]
  congr 2
  funext t
  obtain ⟨n,b⟩ := t
  cases b <;> rfl

theorem WallSpectrum.coordinates_real (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c) (xs : List (ℕ+ × RealBlocks)) :
    (real a c hc xs).coordinates = realDimension xs := by
  rw [coordinates, real, List.map_map]
  rfl

theorem WallSpectrum.coordinates_complex (a : ℂˣ) (c : ℝ≥0) (hc : 0 < c) (xs : List (ℕ+ × ComplexBlocks)) :
    (complex a c hc xs).coordinates = 2 * complexDimension xs := by
  simp [coordinates, complex, WallBlock.coordinates, complexDimension, List.map_map,
    Function.comp_def, List.sum_map_mul_left]

end ArchimedeanFactors

namespace SmoothModel
open Wall WeylLift WeylLift.CompactLabel

namespace Wall.Position

def weight (p : Position) : ℕ := Sum.elim (fun _ => 1) (fun _ => 2) p.type

def count (ps : List Position) : ℕ := (ps.map weight).sum

private theorem sign_count (a s : ℂ) (xs : List (Fin 2 × ℂ)) :
    count (xs.map (sign a s)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + count (xs.map (sign a s)) = xs.length + 1
    rw [ih, Nat.add_comm]

private theorem angular_count (a s : ℂ) (xs : List ComplexCharacterData) :
    count (xs.map (angular a s)) = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 2 + count (xs.map (angular a s)) = 2 * (xs.length + 1)
    rw [ih, mul_add, mul_one, Nat.add_comm]

open private RealPositionList.length_pairs from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallPositions

theorem Term.count_eq {a s : ℂ} {b : WallBlock} {ps} (h : Term a s b ps) : count ps = b.coordinates := by
  cases h with
  | direct X =>
    simp only [count, List.map_map, WallBlock.coordinates, realRank]
    congr 2
    funext b
    cases b <;> rfl
  | complex X => exact angular_count a s X.blocks
  | split hx => rw [sign_count, hx.length]; rfl
  | tensor hx hy =>
    rw [sign_count, RealPositionList.length_pairs, hx.length, hy.length, ← realRank_realPairBlocks]
    rfl

theorem Expansion.count_eq {a s : ℂ} {D : WallSpectrum} {ps} (h : Expansion a s D ps) :
    count ps = D.coordinates := by
  induction h with
  | nil => rfl
  | cons n h _ ih =>
    have hc (p q : List Position) : count (p ++ q) = count p + count q := by simp [count]
    rw [hc, h.count_eq, ih]
    simp [WallSpectrum.coordinates]
  | perm _ he ih => exact (he.map weight).sum_eq.symm.trans ih

theorem count_flatMap {ι : Type*} (s : Finset ι) (ps : ι → List Position) :
    count (s.toList.flatMap ps) = ∑ i ∈ s, count (ps i) := by
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    have hc (p q : List Position) : count (p ++ q) = count p + count q := by simp [count]
    rw [List.flatMap_cons, hc, ih, List.map_cons, List.sum_cons]

end Wall.Position

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart}
  {M : RootBases S} {a : WeylLift S P} {b : WeylLift S Q}
  {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup} {D : WallSpectrum}

theorem Wall.RealRootData.coordinates (c : RealRootData w M a b σ D H) :
    D.coordinates = finrank ℝ w.reverseSpace := by
  obtain ⟨i, hi, -⟩ := c.lower
  let : Unique (Fin (finrank ℝ w.reverseSpace)) := ⟨⟨i⟩, hi⟩
  have he := Fintype.card_unique (α := Fin (finrank ℝ w.reverseSpace))
  rw [Fintype.card_fin] at he
  rw [c.spectrum, he]
  rfl

theorem Wall.ComplexRootData.coordinates (c : ComplexRootData w M a b σ D H) :
    D.coordinates = finrank ℝ w.reverseSpace := by
  obtain ⟨e, -⟩ := c.lower
  have he := ((M.inversionBasis b w).equiv e.toBasis (Equiv.refl _)).finrank_eq.trans
    Complex.finrank_real_complex
  rw [c.spectrum, he]
  rfl

namespace RootSpectrum

/-- Count the real coordinates on each adjacent crossing. -/
def CountsWalls (E : RootSpectrum S) : Prop :=
  ∀ X Y : S.splitPart, ∀ α ∈ (labeling S).pos (chamber X),
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    (E.blocks α).coordinates = finrank ℝ ((chamber X).lift.ratio (chamber Y).lift).reverseSpace

variable {E : RootSpectrum S} {δ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}

theorem MixedRoots.counts (h : E.MixedRoots M δ) : E.CountsWalls := by
  intro X Y α ha hw he
  rcases h X Y α ha hw he with h | h
  · exact h.some.coordinates
  · exact h.some.coordinates

theorem ComplexRoots.counts (h : E.ComplexRoots M δ) : E.CountsWalls := by
  intro X Y α ha hw he
  exact (h X Y α ha hw he).some.coordinates

theorem CountsWalls.crossing (h : E.CountsWalls) (i j : CompactLabel S) :
    ∀ γ ∈ (labeling S).crossings i j, (E.blocks γ).coordinates = rayMultiplicity S γ := by
  classical
  refine CompactLabel.induction (fun l n => ∀ γ ∈ (labeling S).crossings l n,
    (E.blocks γ).coordinates = rayMultiplicity S γ) ?_ ?_ ?_ i j
  · intro l n he γ hγ
    rw [(labeling S).crossings_empty l n he] at hγ
    exact False.elim (Finset.notMem_empty _ hγ)
  · rintro X Y ⟨α, ha, hw, he⟩ γ hγ
    have hh := (labeling S).crossings_cross (chamber X) (chamber Y) ha he
    rw [hh.1, Finset.mem_singleton] at hγ
    rw [hγ, h X Y α ha hw he, finrank_ratio, hh.1, Finset.sum_singleton]
  · intro l n m hb h₁ h₂ γ hγ
    rw [hb.crossings_union] at hγ
    exact (Finset.mem_union.mp hγ).elim (h₁ γ) (h₂ γ)

variable {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {W : WeylLift (P.refinement A) (Q.refinement B)} {x : A.ComplexDual}

theorem MatchesPositions.coordinates {F : RootSpectrum (P.refinement A)}
    (h : F.MatchesPositions w x H D) (hc : F.CountsWalls)
    (hW : W.rep = w.rep) (hK : W.rep ∈ R.maximalCompact)
    (hinner : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸)) :
    D.coordinates = finrank ℝ w.reverseSpace := by
  obtain ⟨ps, hs, hD⟩ := h
  let i : CompactLabel (P.refinement A) := ⟨_, unitLift _, R.maximalCompact.one_mem⟩
  let j : CompactLabel (P.refinement A) := ⟨_, W, hK⟩
  have hr : W = i.lift.ratio j.lift := by
    apply eq_of_rep
    change W.rep = W.rep * (1 : G)⁻¹
    rw [inv_one, mul_one]
  have he : (labeling (P.refinement A)).crossings i j = w.refinedDirections A :=
    (refinedDirections_eq hW hinner hK).symm
  rw [← hD.count_eq, Position.count_flatMap, reverseSpace_refinement hW hinner, hr, finrank_ratio, he]
  apply Finset.sum_congr rfl
  intro γ hγ
  obtain ⟨_, -, _, -, hγ'⟩ := hs γ hγ
  exact hγ'.count_eq.trans (hc.crossing i j γ (he.symm ▸ hγ))

end RootSpectrum
end SmoothModel
end Langlands.Endoscopy.GenericIntertwining
