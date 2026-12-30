import Langlands.Stabilization.Geometric.MWIntegralLevels

/-! # Change of integral coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization

open Descent.GeometricCoefficients Descent.HeightTransfer

variable {F : Type} [Field F] [NumberField F] {X Y : Triplet F}

attribute [local instance] Descent.GeometricCoefficients.affineTripletGroup

/-- For each adelic point the integrality tests hold simultaneously almost everywhere. -/
private theorem integral_at_places (c : IntegralCoordinates X)
    (x : AdelicGroupPoints F X.group.G) :
    ∀ᶠ v : FinitePlace F in cofinite,
      atPlace F X.group.G (.inr v) x ∈ generatorIntegralPoints F X.group.G c.generators v :=
  eventually_all.mpr fun j =>
    eventually_atPlace_evaluation_mem F X.group.G x (c.generators j)

/-- The exceptional set for change of generators is uniform in the local point. -/
private theorem integral_change (e : X = Y) (c : IntegralCoordinates X) (d : IntegralCoordinates Y) :
    ∀ᶠ v : FinitePlace F in cofinite, HEq (c.points v) (d.points v) := by
  subst Y
  filter_upwards [eventually_generatorIntegralPoints_subset F X.group.G c.generators c.generate _
      (integral_at_places d),
    eventually_generatorIntegralPoints_subset F X.group.G d.generators d.generate _
      (integral_at_places c)] with v h k
  exact heq_of_eq (congrArg (Set.preimage (project F X.group.G (FiniteCompletion F v)))
    (Set.Subset.antisymm h k))

/-- Integral levels contain every adelic point almost everywhere and agree almost
everywhere for two inputs on the same triplet. -/
theorem mwIntegralLevels : MWIntegralLevelsStatement := by
  rintro F _ _ V A ⟨c, hc⟩
  constructor
  · intro x
    filter_upwards [hc, integral_at_places c x] with v hv hx h
    rw [hv h]
    change A.coord (.inr v) ((A.coord (.inr v)).symm _) ∈
      generatorIntegralPoints F A.G c.generators v
    rw [MulEquiv.apply_symm_apply]
    exact hx
  · rintro B e ⟨d, hd⟩
    have he : ∀ᶠ v : FinitePlace F in cofinite,
        ∀ h : (Sum.inr v : Place F) ∉ V, HEq (A.levelSet v h) (B.levelSet v h) := by
      filter_upwards [hc, hd, integral_change e c d] with v h₁ h₂ h₃ h
      rw [h₁ h, h₂ h]
      exact h₃
    let s := eventually_cofinite.mp he
    refine ⟨s.toFinset.image Sum.inr, ?_⟩
    intro v h hv
    by_contra hne
    exact hv (Finset.mem_image_of_mem _ (s.mem_toFinset.mpr (fun hall => hne (hall h))))

end Langlands.Stabilization
