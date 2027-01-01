import Langlands.Geometry.Building.KPLocalCoordinateCharacterCongruence
import Langlands.Geometry.Building.KPZeroNormKernel
import Langlands.Geometry.Building.UnramifiedZeroTransport
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.FiniteEtaleSum

/-! # Character congruences on finite products and split tori -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 100000

namespace SplitWeilDepth

/-- Character depth on a commutative group presented as a finite product is
exactly character depth on each coordinate. -/
theorem mem_characterCongruence_product_iff {k : Type u} [Field k]
    (v : AddValuation k (WithTop ℝ)) {I : Type u} [Fintype I]
    (Q : I → GroupScheme (Spec (CommRingCat.of k))) [∀ i, IsCommMonObj (Q i).X]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsCommMonObj H.X]
    (f : H ≅ GroupScheme.pi Q) (r : ℝ≥0) (x : rationalPoints H) :
    x ∈ characterCongruence v H r ↔ ∀ i,
      rationalPoints.map (f.hom ≫ Pi.π Q i) x ∈ characterCongruence v (Q i) r := by
  classical
  refine ⟨fun hx i => map_characterCongruence_le v _ r ⟨x, hx, rfl⟩, fun h => ?_⟩
  let p := fun i => f.hom ≫ Pi.π Q i
  let q : ∀ i, Q i ⟶ H := fun i => FiniteEtaleSum.coordinate i ≫ f.inv
  have hprod : x = ∏ i, rationalPoints.map (q i) (rationalPoints.map (p i) x) := by
    have hinj : Function.Injective (rationalPoints.map f.hom) := by
      refine Function.LeftInverse.injective (g := rationalPoints.map f.inv) ?_
      intro z
      rw [← rationalPoints.map_comp_apply, f.hom_inv_id]
      simp [rationalPoints.map_apply]
    apply hinj
    apply (piPointsEquiv Q _).injective
    funext i
    change rationalPoints.map (p i) x = rationalPoints.map (p i) _
    rw [map_prod, Finset.prod_eq_single i]
    · rw [← rationalPoints.map_comp_apply]
      have he : q i ≫ p i = 𝟙 _ := by simp [q, p, FiniteEtaleSum.coordinate]
      simp [he, rationalPoints.map_apply]
    · intro j _ hji
      rw [← rationalPoints.map_comp_apply]
      have he : q j ≫ p i = 1 := by simp [q, p, FiniteEtaleSum.coordinate, hji]
      rw [he]
      change (rationalPoints.map (p j) x) ≫ (1 : (Q j).X ⟶ (Q i).X) = 1
      rw [MonObj.comp_one]
    · simp
  rw [hprod]
  exact Subgroup.prod_mem _ fun i _ => map_characterCongruence_le v (q i) r ⟨_, h i, rfl⟩

/-- For a split torus, every geometric character test is the extension of a
rational character test. -/
theorem mem_extended_of_split_iff (L Ω : Type u) [Field L] [Field Ω] [Algebra L Ω]
    (T : CommGroupScheme (Spec (CommRingCat.of L))) (hT : IsSplitTorus T.toGrp)
    (v : AddValuation Ω (WithTop ℝ)) {r : ℝ≥0} (hr : 0 < r) (x : rationalPoints T.toGrp) :
    rationalExtend L Ω T.toGrp x ∈ characterCongruence v (baseChanged L Ω T.toGrp) r ↔
      ∀ χ : rationalCharacters T.toGrp, ((r : ℝ) : WithTop ℝ) ≤
        v (algebraMap L Ω ((rationalCharacterEval χ x : L) - 1)) := by
  have hχ : Function.Surjective (rationalCharacters.baseChange (baseMap L Ω) (G := T.toGrp)) :=
    (hT.characterLattice_baseChange_bijective (baseMap L Ω) T).surjective
  rw [mem_characterCongruence, hχ.forall]
  refine forall_congr' fun χ => ?_
  rw [rationalCharacterEval_extend, mem_addValuationUnitFiltration_of_pos _ hr]
  change ((r : ℝ) : WithTop ℝ) ≤
    v (algebraMap L Ω (rationalCharacterEval χ x : L) - 1) ↔ _
  rw [map_sub (algebraMap L Ω), map_one (algebraMap L Ω)]

end SplitWeilDepth
end Langlands.Geometry.Building
