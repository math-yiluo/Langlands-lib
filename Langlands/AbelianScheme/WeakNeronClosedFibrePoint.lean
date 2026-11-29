import Langlands.AbelianScheme.WeakNeronMappingProperty
import Langlands.AbelianScheme.Basic

/-! # A scheme with the weak Néron mapping property has a point over the closed point -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open NeronModelInfra

/-- Let `R` be a local ring with an `R`-algebra `K` which is a field, `B` an abelian variety
over `K`, and `W` a scheme over `Spec R` whose generic fibre is isomorphic to `B` over `K` and
which has the weak Néron mapping property. Then some point of `W` lies over the closed point
of `Spec R`. -/
theorem exists_closedFibre_point_of_weakNeronMappingProperty (R K : Type u) [CommRing R]
    [IsLocalRing R] [Field K] [Algebra R K] (B : AbelianScheme (Spec (CommRingCat.of K)))
    (W : Over (Spec (CommRingCat.of R)))
    (e : B.X ≅ (Over.pullback (specGenericFibreInclusion R K)).obj W)
    (hW : WeakNeronMappingProperty R K W.hom) :
    ∃ w : W.left, W.hom.base w = IsLocalRing.closedPoint R := by
  have h1 : e.hom.left ≫ pullback.snd W.hom (specGenericFibreInclusion R K) = B.X.hom :=
    Over.w e.hom
  have h2 : η[B.X].left ≫ B.X.hom = 𝟙 _ := Over.w η[B.X]
  obtain ⟨V, v, -, hcomp, -⟩ := hW (Spec (CommRingCat.of R)) (𝟙 _) inferInstance
    ⟨pullback.snd (𝟙 _) (specGenericFibreInclusion R K) ≫ η[B.X].left ≫ e.hom.left, by
      rw [Category.assoc, Category.assoc, h1, h2]
      exact Category.comp_id _⟩
  let t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R) := 𝟙 _
  let x₀ : {x : Spec (CommRingCat.of R) // t.base x = IsLocalRing.closedPoint R} :=
    ⟨IsLocalRing.closedPoint R, rfl⟩
  obtain ⟨Z, hZ, -⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    {x₀} isIrreducible_singleton
  obtain ⟨x, -, hxV⟩ := hcomp Z hZ
  refine ⟨v.1.base ⟨x.1, hxV⟩, ?_⟩
  have hv : (v.1 ≫ W.hom).base ⟨x.1, hxV⟩ = (V.ι ≫ 𝟙 _).base ⟨x.1, hxV⟩ := by rw [v.2]
  exact hv.trans x.2

end Langlands.AbelianScheme
