import Langlands.Endoscopy.GenericIntertwining.RationalLifts
import Langlands.GroupScheme.Rational.RootSignParabolicLie
import Langlands.GroupScheme.Dynamic.ConnectedProof

/-! # The common outer parabolic of a signed maximal step -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open InversionProduct ClassicalTable SignedPermutation

universe u
set_option maxHeartbeats 1200000

variable {m : ℕ} {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m} {r : Root m}

namespace BlockWeights

/-- The crossing label changes sign from positive to negative. -/
theorem crossing (move : MaximalMove v σ r) (a b : BlockWeights m) :
    0 < a.value v r ∧ b.value σ r < 0 := by
  obtain ⟨he, hn⟩ := move.inversions_eq
  refine ⟨(a.positive_iff _ _).mpr hn, lt_of_le_of_ne ?_ (b.value_ne _ _)⟩
  exact le_of_not_gt (fun h => (b.positive_iff _ _).mp h (by rw [he]; simp))

/-- Positive roots on the wall are exactly the common positive roots. The weights
of the two cocharacters can vary independently. -/
theorem Pattern.wall_pos {x y z : ℤ} (H : Pattern d₀ d₁ d₂ v σ x y z)
    (move : MaximalMove v σ r) :
    0 < (-d₂.value σ r) * y + d₁.value v r * z ↔ 0 < y ∧ 0 < z := by
  obtain ⟨ha, hb⟩ := crossing move d₁ d₂
  have hc := neg_pos.mpr hb
  refine ⟨fun hw => ?_, fun h => add_pos (mul_pos hc h.1) (mul_pos ha h.2)⟩
  rcases H with ⟨-, rfl, rfl⟩ | ⟨j, c, -, rfl, rfl⟩
  · simp at hw
  by_cases hj : j = r
  · subst j
    have hzero : (-d₂.value σ r) * (c * d₁.value v r) + d₁.value v r * (c * d₂.value σ r) = 0 := by ring
    rw [hzero] at hw
    exact (lt_irrefl _ hw).elim
  have hp : 0 < d₁.value v j ↔ 0 < d₂.value σ j := by
    rw [positive_iff, positive_iff, move.inversions_eq.1, Finset.mem_insert]
    simp [hj]
  have hn : d₁.value v j < 0 ↔ d₂.value σ j < 0 := by
    have h₁ := d₁.value_ne v j
    have h₂ := d₂.value_ne σ j
    omega
  have he : 0 < c * d₁.value v j ↔ 0 < c * d₂.value σ j := by
    rw [mul_pos_iff, mul_pos_iff, hp, hn]
  by_cases h : 0 < c * d₁.value v j
  · exact ⟨h, he.mp h⟩
  · exact (not_le.mpr hw (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt h))
      (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt (mt he.mpr h))))).elim

end BlockWeights

namespace RationalWeyl

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {s t e : cocharacterLattice S}

/-- Integral cocharacter on the wall, obtained by cancelling the crossing label. -/
def wall (t e : cocharacterLattice S) (a b : BlockWeights m)
    (v σ : SignedPermutation m) (r : Root m) : cocharacterLattice S :=
  (-b.value σ r) • t + a.value v r • e

variable [IsAffineHom G.X.hom]
variable (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (move : MaximalMove v σ r)

include H move in
theorem BlockPairings.wall_signs {α : characterLattice S} (hα : α ∈ relativeRoots i) :
    let w := latticePairing S α (wall t e d₁ d₂ v σ r)
    let y := latticePairing S α t
    let z := latticePairing S α e
    (0 < w ↔ 0 < y ∧ 0 < z) ∧ (w < 0 ↔ y < 0 ∧ z < 0) := by
  dsimp only [wall]
  rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
  refine ⟨(H α hα).wall_pos move, ?_⟩
  simpa only [Int.cast_id, mul_neg, ← neg_add, neg_pos] using (H α hα).neg.wall_pos move

private theorem nested (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (a b : cocharacterLattice S)
    (h : ∀ α ∈ relativeRoots i, (0 ≤ latticePairing S α a → 0 ≤ latticePairing S α b) ∧
      (latticePairing S α a = 0 → latticePairing S α b = 0)) :
    Dynamic.IsCompatibleNestedPair (CommGroupScheme.groupHom a ≫ i)
      (CommGroupScheme.groupHom b ≫ i) := by
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  apply Dynamic.isCompatibleNestedPair_of_torus i hi a b
  · apply (RelativeRoot.parabolic_le_iff_nonnegative_rootSupport dynamicConnected
      hi.isSplitSubtorus.1 i a b).mpr
    exact fun α hα => (h α hα).1
  · apply StandardLeviSplitComponent.dynamicCentralizer_le_of_zero_imp hG hi.isSplitSubtorus.1 i
    exact fun α hα => (h α hα).2

include H move in
/-- Both parabolics refine the same wall parabolic, with literal Levi inclusions. -/
theorem BlockPairings.nested_wall (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) :
    let Q := CommGroupScheme.groupHom (wall t e d₁ d₂ v σ r) ≫ i
    Dynamic.IsCompatibleNestedPair (CommGroupScheme.groupHom t ≫ i) Q ∧
      Dynamic.IsCompatibleNestedPair (CommGroupScheme.groupHom e ≫ i) Q := by
  constructor <;> apply nested hG hi <;> intro α hα <;>
    have h := H.wall_signs move hα <;> dsimp only at h <;> omega

end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
