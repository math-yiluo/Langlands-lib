import Langlands.Representation.RealReductive.HullTorusCentralizerProof
import Langlands.Representation.RealReductive.ConnectedRealPointsComplexHull
import Langlands.Representation.RealReductive.LeviGroup

/-! # Connected real points for the full Levi -/

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

/-- The full Levi attached to a parabolic pair has connected real points whenever
the ambient real reductive group does. -/
theorem ParabolicPair.leviGroup_isConnectedRealPoints_of_connectedRealPoints (P : ParabolicPair R)
    (hR : R.IsConnectedRealPoints) : P.leviGroup.IsConnectedRealPoints := by
  constructor
  · refine le_antisymm P.leviGroup.range_le ?_
    intro u hu
    change u ∈ P.leviHull at hu
    have huR := (P.mem_leviHull.mp hu).1
    rw [← hR.1] at huR
    obtain ⟨g, rfl⟩ := huR
    have hg := ((centralizerRealReductive A G R P).1.2.2.2.1 g).mpr hu
    exact ⟨⟨g, hg⟩, rfl⟩
  · change ∀ p ∈ polynomialFunctions A,
      (∀ u ∈ connectedComponent (1 : R.hullCentralizer P.splitPart), p (u : Aˣ) = 0) →
        ∀ u ∈ R.hullCentralizer P.splitPart, p (u : A) = 0
    exact hullTorusCentralizer A G R P.splitPart hR
      (fun X hX => ⟨P.splitPart_le hX, P.dagger_eq X hX⟩) P.commute

/-- The complex hull of the full Levi of a parabolic pair. -/
noncomputable def ParabolicPair.complexLeviHull (P : ParabolicPair R) :
    Subgroup (ℂ ⊗[ℝ] A)ˣ :=
  P.leviGroup.complexHull

local notation "jˣ" => Units.map (RingHom.toMonoidHom
  (AlgHom.toRingHom (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] ℂ ⊗[ℝ] A)))

/-- The real points of the complex full Levi are the centralizer of the split
component in the ambient real hull. -/
theorem ParabolicPair.includeRight_mem_complexLeviHull_iff (P : ParabolicPair R)
    (hR : R.IsConnectedRealPoints) (u : Aˣ) :
    jˣ u ∈ P.complexLeviHull ↔ u ∈ P.leviHull :=
  P.leviGroup.includeRight_mem_complexHull_iff (P.leviGroup_isConnectedRealPoints_of_connectedRealPoints hR) u

/-- Every element of the full zero Levi maps into the complex hull of the
full Levi. -/
theorem ParabolicPair.zeroLevi_toUnits_mem_complexLeviHull (P : ParabolicPair R)
    (hR : R.IsConnectedRealPoints) (g : P.zeroLeviSubgroup) :
    jˣ (P.zeroLevi.toUnits g) ∈ P.complexLeviHull := by
  let gL : P.leviSubgroup := ⟨g, g.property.1⟩
  exact (P.includeRight_mem_complexLeviHull_iff hR _).mpr
    (P.leviGroup.toUnits_mem_hull gL)

end Langlands.RealReductive
