import Langlands.Endoscopy.GenericIntertwining.RationalCoordinates
import Langlands.GroupScheme.Rational.DynamicUnipotentIntersectionRoots
import Langlands.GroupScheme.Rational.RelativeTitsNondegeneracy

/-! # Signed block cocharacters and distance additivity of rational parabolics -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open InversionProduct ClassicalTable SignedPermutation Induction

universe u v z

/-- Strictly decreasing positive integral weights on the ordered blocks. -/
structure BlockWeights (m : ℕ) where
  weight : Fin m → ℤ
  pos : ∀ i, 0 < weight i
  decreasing : StrictAnti weight

namespace BlockWeights

variable {m : ℕ} (d : BlockWeights m)

/-- Evaluate a signed single index or a pair difference on the cocharacter. -/
def value (w : SignedPermutation m) : Root m → ℤ
  | .inr i => if w.neg i then -d.weight (w.perm i) else d.weight (w.perm i)
  | .inl (p, b) =>
    let i := p.val.1
    let j := p.val.2
    (if w.neg i then -d.weight (w.perm i) else d.weight (w.perm i)) -
      (if w.neg j ^^ b then -d.weight (w.perm j) else d.weight (w.perm j))

private theorem pair_iff (w : SignedPermutation m) (i j : Fin m) (h : i < j) (b : Bool) :
    0 < (if w.neg i then -d.weight (w.perm i) else d.weight (w.perm i)) -
      (if w.neg j ^^ b then -d.weight (w.perm j) else d.weight (w.perm j)) ↔
      ¬w.inverted i j b = true := by
  have hne := w.perm.injective.ne h.ne
  have hi := d.pos (w.perm i)
  have hj := d.pos (w.perm j)
  rcases lt_or_gt_of_ne hne with hlt | hlt <;> have hd := d.decreasing hlt <;>
    cases ei : w.neg i <;> cases ej : w.neg j <;> cases b <;>
    simp [inverted, ei, ej, hlt, hlt.not_gt] <;> omega

theorem positive_iff (w : SignedPermutation m) (j : Root m) :
    0 < d.value w j ↔ j ∉ inversions w := by
  rcases j with ⟨⟨⟨i,j⟩, h⟩,b⟩ | i
  · simpa [value, inversions] using
      d.pair_iff w i j (mem_pairs.mp h) b
  · cases e : w.neg i <;> simp [value, inversions, e, d.pos, (d.pos _).le]

/-- The pairings of one relative root with the initial, intermediate and
final cocharacters. A root of the common Levi has zero pairings. -/
def Pattern (d₀ d₁ d₂ : BlockWeights m) (v σ : SignedPermutation m) (x y z : ℤ) : Prop :=
  (x = 0 ∧ y = 0 ∧ z = 0) ∨ ∃ j : Root m, ∃ c : ℤ,
    x = c * d₀.value (initial m) j ∧ y = c * d₁.value v j ∧ z = c * d₂.value σ j

variable {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m} {r : Root m} {x y z : ℤ}

theorem Pattern.neg (h : Pattern d₀ d₁ d₂ v σ x y z) : Pattern d₀ d₁ d₂ v σ (-x) (-y) (-z) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨j, c, rfl, rfl, rfl⟩
  · exact Or.inl (by simp)
  · exact Or.inr ⟨j, -c, by simp⟩

theorem Pattern.between (h : Pattern d₀ d₁ d₂ v σ x y z) (move : MaximalMove v σ r)
    (hx : 0 < x) (hz : 0 < z) : 0 < y := by
  rcases h with ⟨rfl, -, -⟩ | ⟨j, c, rfl, rfl, rfl⟩
  · exact (lt_irrefl _ hx).elim
  have h₀ : 0 < d₀.value (initial m) j := (d₀.positive_iff _ _).mpr (by simp)
  have hc := pos_of_mul_pos_left hx h₀.le
  refine mul_pos hc ((d₁.positive_iff _ _).mpr ?_)
  have hn := (d₂.positive_iff _ _).mp (pos_of_mul_pos_right hz hc.le)
  rw [move.inversions_eq.1] at hn
  exact fun hj => hn (Finset.mem_insert_of_mem hj)

end BlockWeights

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

variable {K : OpenSubgroup (RationalPoint k G.X)} {m : ℕ}
    {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)}


/-- One relative root can restrict to a multiple of a block root. -/
def BlockPairings (i : S.toGrp ⟶ G) (s t e : cocharacterLattice S)
    (d₀ d₁ d₂ : BlockWeights m) (v σ : SignedPermutation m) : Prop :=
  ∀ α ∈ relativeRoots i, BlockWeights.Pattern d₀ d₁ d₂ v σ
    (latticePairing S α s) (latticePairing S α t) (latticePairing S α e)

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [LocallyOfFiniteType G.X.hom] in
theorem BlockPairings.distance {s t e : cocharacterLattice S} {d₀ d₁ d₂ : BlockWeights m}
    {v σ : SignedPermutation m} {r : Root m}
    (h : BlockPairings i s t e d₀ d₁ d₂ v σ) (L : Level i K) (move : MaximalMove v σ r) :
    IsDistanceAdditive (CommGroupScheme.groupHom s ≫ i) (CommGroupScheme.groupHom t ≫ i)
      (CommGroupScheme.groupHom e ≫ i) := by
  have hS := L.torus.isSplitSubtorus.1
  have hG := L.reductive
  constructor
  · apply RelativeRoot.dynamicUnipotent_inf_le_of_positiveRoots hG.smooth hG.connectedSpace hS i
    intro α hα hx
    exact (h α hα.1).between move hx hα.2
  · change radical (Dynamic.oppositeCocharacter (CommGroupScheme.groupHom s ≫ i)) ⊓
        radical (Dynamic.oppositeCocharacter (CommGroupScheme.groupHom e ≫ i)) ≤
      radical (Dynamic.oppositeCocharacter (CommGroupScheme.groupHom t ≫ i))
    simp only [← groupHom_neg_comp_eq_oppositeCocharacter]
    apply RelativeRoot.dynamicUnipotent_inf_le_of_positiveRoots hG.smooth hG.connectedSpace hS i
    intro α hα hx
    have hz := hα.2
    rw [map_neg] at hx hz ⊢
    exact (h α hα.1).neg.between move hx hz

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
    {U : Subgroup (RationalPoint k G.X)} {ρ : U →* ℂˣ}
    {p : LiftProduct a b w} {X : w.Segment ρ V}
    {v σ : SignedPermutation m} {r : Root m}

/-- Operator composition with the correction for the chosen representative. -/
theorem eq_comp (q : p.Split X) (move : MaximalMove v σ r) (L : Level i K)
    {s t e : cocharacterLattice S} {d₀ d₁ d₂ : BlockWeights m}
    (hs : moved χ a.rep = CommGroupScheme.groupHom s ≫ i)
    (ht : ψ = CommGroupScheme.groupHom t ≫ i)
    (he : moved ξ b.rep⁻¹ = CommGroupScheme.groupHom e ≫ i)
    (h : BlockPairings i s t e d₀ d₁ d₂ v σ)
    (hb : OnTorus i (moved ψ b.rep)) (hξ : OnTorus i ξ)
    (hw : OnTorus i (moved χ w.rep)) (hK : b.rep ∈ K)
    (B : RootBoxes.{z} m) (ca : Coordinates B (inversions v) a K)
    (cb : Coordinates B {r} b K) (cw : Coordinates B (inversions σ) w K)
    (hπ : IsSmooth X.π) (hl : ca.Integrates X.π q.first)
    (hr : cb.Integrates (a.act X.π) q.second) (hX : cw.Integrates X.π X.J) :
    X.J = ((datum ξ).map (p.align X.π)).comp (q.second.comp q.first) := by
  have hd : IsDistanceAdditive (moved χ a.rep) ψ (moved ξ b.rep⁻¹) := by
    rw [hs, he, ht]
    exact h.distance L move
  exact (calibrated q move L ⟨s, hs⟩ ⟨t, ht⟩ hb hξ ⟨e, he⟩ hw hd hK B ca cb cw hπ hl hr hX).eq_comp

end RationalWeyl

end Langlands.Endoscopy.GenericIntertwining
