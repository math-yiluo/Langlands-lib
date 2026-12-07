import Langlands.Geometry.Manifold.SmoothGroupConjugationLie
import Langlands.Representation.Archimedean.FiniteDimensionalCoefficientAlgebra
import Langlands.Representation.Archimedean.HarishChandraRegularSet
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ

/-! # Haar measure of the singular locus on a component containing a regular element -/

noncomputable section

open Langlands.Geometry.Manifold MeasureTheory Set
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Archimedean

universe uE uH uG

variable {G : Type uG} [Group G]

private theorem isFiniteDimensionalCoefficient_charpoly_coeff_sub_one
    {V : Type uE} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (k : ℕ) :
    IsFiniteDimensionalCoefficient.{uE}
      (fun g : G => (LinearMap.charpoly (ρ g - 1)).coeff k) := by
  let A := finiteDimensionalCoefficientAlgebra.{uE} G
  let S (g : G) : Module.End ℝ V := ρ g - 1
  let M (g : G) : Matrix ι ι ℝ :=
    LinearMap.toMatrix b b (S g)
  have hentry (i j : ι) : (fun g => M g i j) ∈ A := by
    have hρ : (fun g => b.coord i (ρ g (b j))) ∈ A :=
      isFiniteDimensionalCoefficient_coefficient ρ (b j) (b.coord i)
    have hconst : (algebraMap ℝ (G → ℝ)) (b.coord i (b j)) ∈ A :=
      A.algebraMap_mem _
    have heq : (fun g => M g i j) =
        (fun g => b.coord i (ρ g (b j))) - (algebraMap ℝ (G → ℝ)) (b.coord i (b j)) := by
      funext g
      change LinearMap.toMatrix b b (ρ g - 1) i j =
        b.coord i (ρ g (b j)) - b.coord i (b j)
      rw [LinearMap.toMatrix_apply]
      exact map_sub (b.coord i) _ _
    rw [heq]
    exact A.sub_mem hρ hconst
  let p := (Matrix.charpoly.univ ℝ ι).coeff k
  let entries (ij : ι × ι) (g : G) : ℝ := M g ij.1 ij.2
  have heq : (fun g : G => (S g).charpoly.coeff k) =
      fun g => MvPolynomial.eval (fun ij => entries ij g) p := by
    funext g
    calc
      (S g).charpoly.coeff k = (M g).charpoly.coeff k :=
        congrArg (fun p : Polynomial ℝ => p.coeff k)
          (LinearMap.charpoly_toMatrix (S g) b).symm
      _ = _ := (Matrix.charpoly.univ_coeff_eval₂Hom ι (RingHom.id ℝ)
        (fun ij => entries ij g) k).symm
  change IsFiniteDimensionalCoefficient.{uE} (fun g => (S g).charpoly.coeff k)
  rw [heq]
  exact isFiniteDimensionalCoefficient_eval entries (fun ij => hentry ij.1 ij.2) p

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

/-- The derivative of conjugation at the identity, as a group representation on the
tangent space. -/
def tangentAdjointRepresentation : Representation ℝ G E where
  toFun g := (groupTangentConjugation I g).toLinearMap
  map_one' := by
    rw [groupTangentConjugation_one]
    rfl
  map_mul' g h := by
    rw [groupTangentConjugation_mul]
    rfl

variable [FiniteDimensional ℝ E]

/-- Each coefficient of the characteristic polynomial of `Ad(g) - 1` is a
finite-dimensional coefficient function of the group. -/
theorem isFiniteDimensionalCoefficient_shiftedAdjointCharpoly_coeff (k : ℕ) :
    IsFiniteDimensionalCoefficient.{uE} (fun g : G => (shiftedAdjointCharpoly I g).coeff k) :=
  isFiniteDimensionalCoefficient_charpoly_coeff_sub_one (tangentAdjointRepresentation I)
    (Module.finBasis ℝ E) k

omit [LieGroup I ∞ G] in
/-- The coefficient at the shifted trailing degree of a regular element detects
regularity throughout the group. -/
theorem shiftedAdjointCharpoly_coeff_ne_zero_iff_of_regular {b : G}
    (hb : IsHarishChandraRegular I b) (g : G) :
    (shiftedAdjointCharpoly I g).coeff (adjointGeneralizedFixedDimension I b) ≠ 0 ↔
      IsHarishChandraRegular I g := by
  constructor
  · intro hnz x
    rw [adjointGeneralizedFixedDimension_eq_natTrailingDegree I g]
    exact (Polynomial.natTrailingDegree_le_of_ne_zero hnz).trans (hb x)
  · intro hg
    rw [← le_antisymm (hg b) (hb g), adjointGeneralizedFixedDimension_eq_natTrailingDegree I g]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (LinearMap.charpoly_monic _).ne_zero

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The singular set in a connected component containing a regular element is Haar-null. -/
theorem measure_zero_not_isHarishChandraRegular_on_connectedComponent
    (μ : Measure G) [μ.IsHaarMeasure] {a b : G}
    (hb : b ∈ connectedComponent a) (hreg : IsHarishChandraRegular I b) :
    μ {g | g ∈ connectedComponent a ∧ ¬ IsHarishChandraRegular I g} = 0 := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  let k := adjointGeneralizedFixedDimension I b
  have hset : {g | g ∈ connectedComponent a ∧ ¬ IsHarishChandraRegular I g} =
      {g | g ∈ connectedComponent a ∧ (shiftedAdjointCharpoly I g).coeff k = 0} := by
    ext g
    simp only [mem_ofPred_eq, ← shiftedAdjointCharpoly_coeff_ne_zero_iff_of_regular I hreg,
      not_not, k]
  rw [hset]
  exact IsFiniteDimensionalCoefficient.measure_zero_on_connectedComponent
    (isFiniteDimensionalCoefficient_shiftedAdjointCharpoly_coeff I k)
    (continuous_shiftedAdjointCharpoly_coeff I k) μ hb
    ((shiftedAdjointCharpoly_coeff_ne_zero_iff_of_regular I hreg b).mpr hreg)

/-- For a group with countably many components, conullness follows from a regular
element in each component. -/
theorem measure_zero_not_isHarishChandraRegular_of_each_component
    [Countable (ConnectedComponents G)] (μ : Measure G) [μ.IsHaarMeasure]
    (hreg : ∀ a : G, ∃ b ∈ connectedComponent a, IsHarishChandraRegular I b) :
    μ {g | ¬ IsHarishChandraRegular I g} = 0 := by
  have hcover : {g | ¬ IsHarishChandraRegular I g} =
      ⋃ c : ConnectedComponents G, {g : G | ConnectedComponents.mk g = c ∧
        ¬ IsHarishChandraRegular I g} := by
    ext g
    simp
  rw [hcover]
  apply measure_iUnion_null
  intro c
  refine Quotient.inductionOn' c ?_
  intro a
  obtain ⟨b, hb, hreg⟩ := hreg a
  change μ {g : G | (g : ConnectedComponents G) = (a : ConnectedComponents G) ∧
    ¬ IsHarishChandraRegular I g} = 0
  simpa only [ConnectedComponents.coe_eq_coe'] using
    measure_zero_not_isHarishChandraRegular_on_connectedComponent I μ hb hreg

/-- On a connected finite-dimensional Lie group, the regular locus is Haar-conull. -/
theorem measure_zero_not_isHarishChandraRegular [ConnectedSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] :
    μ {g | ¬ IsHarishChandraRegular I g} = 0 := by
  classical
  have hex : ∃ n, ∃ g : G, adjointGeneralizedFixedDimension I g = n := ⟨_, 1, rfl⟩
  obtain ⟨b, hb⟩ := Nat.find_spec hex
  have hreg : IsHarishChandraRegular I b := by
    intro x
    rw [hb]
    exact Nat.find_min' hex ⟨x, rfl⟩
  simpa [PreconnectedSpace.connectedComponent_eq_univ] using
    measure_zero_not_isHarishChandraRegular_on_connectedComponent I μ
      (a := 1) (by simp [PreconnectedSpace.connectedComponent_eq_univ]) hreg

end Langlands.Archimedean
