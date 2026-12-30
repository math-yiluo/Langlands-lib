import Langlands.Stabilization.Geometric.HyperspecialUnit
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Adjoint conjugacy of normalized units and their orbital integrals -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

universe u v

namespace Langlands.Stabilization.Geometric

/-- Transport of the quotient measures and the class factors preserves evaluation
when the two test functions agree along the map `a`. -/
theorem OrbitalIntegrals.eval_transport {X : Type u} {R : OrbitalIntegrals.{u,v} X}
    {a : X → X} (h : R.Transports a) {f g : X → ℂ} (hg : ∀ x, g (a x) = f x) :
    R.eval g = R.eval f := by
  obtain ⟨σ, hσ⟩ := h
  unfold eval
  rw [← finsum_comp_equiv σ]
  apply finsum_congr
  intro c
  let := R.measurable c
  let := R.measurable (σ c)
  obtain ⟨hc, e, he, hq⟩ := hσ c
  rw [hc, ← he.integral_comp' (fun q => g (R.point (σ c) q))]
  simp only [hq, hg]

/-- Acting by a fixed rational point is postcomposition by a scheme morphism. -/
private theorem continuous_act_point {F : Type u} [Field F] [TopologicalSpace F]
    {G Gad : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (a : AutomorphicAction Gad G) (m : rationalPoints Gad) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    Continuous (a.act m) := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let t := Over.mkIdTerminal (X := Spec (CommRingCat.of F))
  let b : G.X ⟶ G.X := a.act (t.from G.X ≫ m) (𝟙 G.X)
  have h : (fun x : rationalPoints G => x ≫ b) = a.act m := by
    funext x
    change x ≫ a.act _ (𝟙 G.X) = _
    rw [a.naturality, Category.comp_id, ← Category.assoc,
      t.hom_ext (x ≫ t.from G.X) (𝟙 _), Category.id_comp]
  rw [← h]
  exact continuous_rationalPointMap F b

/-- Adjoint conjugacy preserves the subgroup volume, transports the normalized unit
pointwise and preserves its evaluation on every compatible family of quotients. -/
theorem hyperspecialUnit : HyperspecialUnitStatement.{u,v} := by
  intro haar F _ _ _ _ G Gad p hp
  have := hp.isConnectedReductive.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  intro _ _ dg _ K K' m hK' himage
  have inj : Function.Injective (hp.innerAction.act m) :=
    (hp.innerAction.pointAut _ m).injective
  have hpre : hp.innerAction.act m ⁻¹' (K' : Set (rationalPoints G)) = K := by
    rw [← himage, Set.preimage_image_eq _ inj]
  have vol : dg K' = dg K := by
    calc
      _ = dg.map (hp.innerAction.act m) K' := by rw [haar F G Gad p hp dg m]
      _ = dg K := by
        rw [Measure.map_apply (continuous_act_point hp.innerAction m).measurable
          hK'.measurableSet, hpre]
  have ht : ∀ x, normalizedUnit dg K' (hp.innerAction.act m x) = normalizedUnit dg K x := by
    intro x
    have hx : hp.innerAction.act m x ∈ (K' : Set (rationalPoints G)) ↔ x ∈ (K : Set _) :=
      Set.ext_iff.mp hpre x
    unfold normalizedUnit
    by_cases hmem : x ∈ (K : Set (rationalPoints G))
    · rw [Set.indicator_of_mem (hx.mpr hmem), Set.indicator_of_mem hmem, vol]
    · rw [Set.indicator_of_notMem (mt hx.mp hmem), Set.indicator_of_notMem hmem]
  exact ⟨vol, ht, fun _ hR => OrbitalIntegrals.eval_transport hR ht⟩

end Langlands.Stabilization.Geometric
