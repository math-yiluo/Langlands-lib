import Langlands.Endoscopy.SimultaneousTransfer.FilteredJacobian
import Langlands.Endoscopy.SimultaneousTransfer.RadicalFixed
import Langlands.Endoscopy.SimultaneousTransfer.RadicalExponential

/-! # The twisted Levi Jacobian from filtered coordinates on the radical -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.HarmonicAnalysis
open scoped PointInstances

universe u

/-- It suffices to construct filtered exponential coordinates on each rational radical. -/
def LeviJacobianReductionStatement : Prop :=
  (∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] (α : G ≅ G) (β : M ≅ M) (L : LeviCoordinates α β),
    L.ExpCoordinates) → LeviJacobianStatement.{u}

set_option maxHeartbeats 800000 in
theorem LeviCoordinates.jacobian_of_coordinates {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M}
    (L : LeviCoordinates α β) (h : L.ExpCoordinates) :
    (∀ y, L.chart.root y ^ 2 = L.modulus y) ∧
    ∀ y, L.Toral y → L.chart.Jacobian y (L.jac y) := by
  obtain ⟨d, e, E, -, hneg, ha, hb, hW⟩ := h
  have : LocallyCompactSpace (Fin d → F) := locallyCompactSpace_of_finiteDimensional F _
  have : SecondCountableTopology (Fin d → F) := secondCountableTopology_of_finiteDimensional F _
  have : LocallyCompactSpace L.chart.U := E.symm.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology L.chart.U := E.symm.isInducing.secondCountableTopology
  suffices h : ∀ y, L.chart.root y ^ 2 = L.modulus y ∧
      (L.Toral y → L.chart.Jacobian y (L.jac y)) from
    ⟨fun y => (h y).1, fun y => (h y).2⟩
  intro y
  obtain ⟨N, W, h₀, hN, hanti, hs, hmul⟩ := hW y
  let A := Lie.targetMapLinear (L.action y).hom F
  let B := Lie.targetMapLinear (L.action y).inv F
  let A' := e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap
  let B' := e.toLinearMap ∘ₗ B ∘ₗ e.symm.toLinearMap
  obtain ⟨hm, hc⟩ := ParabolicChart.map_action_and_commutator L.chart.du W N h₀ hN hanti
    E hmul hneg (L.chart.adU y) A' B' (ha y) (hb y) (fun i => congrArg SetLike.coe (hs i))
  constructor
  · have hdet : A'.det = A.det := LinearMap.det_conj A e
    rw [hdet] at hm
    apply ParabolicChart.scale_unique L.chart.du
    rw [ENNReal.coe_pow, ← L.chart.modulus]
    exact hm
  · intro hy
    have hfix (x) (hx : A' x = x) : x = 0 := by
      have he : A (e.symm x) = e.symm x := by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply]
        exact hx
      have hz := L.lie_fixed_eq_zero y hy (e.symm x) he
      apply e.symm.injective
      rwa [map_zero]
    have hdet : LinearMap.det (LinearMap.id - B') = LinearMap.det (LinearMap.id - B) := by
      rw [← LinearMap.det_conj (LinearMap.id - B) e]
      congr 1
      ext x
      simp [B']
    obtain ⟨hp, hm'⟩ := hc hfix
    rw [hdet] at hp hm'
    exact L.chart.jacobian_of_map y (L.jac y) hp hm'

theorem leviJacobian_of_expCoordinates : LeviJacobianReductionStatement.{u} := by
  intro h F _ _ _ _ _ G M _ _ _ _ α β L
  exact L.jacobian_of_coordinates (h G M α β L)

end Langlands.Endoscopy.SimultaneousTransfer
