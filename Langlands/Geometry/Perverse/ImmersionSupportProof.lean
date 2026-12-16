import Langlands.Geometry.Perverse.ImmersionSupport
import Langlands.Geometry.Perverse.GeometricEvaluationProof
import WeilConjectures.AlgebraicGeometry.ClosurePointDimension

/-! # The support inequality on locally closed subschemes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj CategoryTheory.Functor
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y Z : Scheme.{u}} (j : Y ⟶ X) [IsImmersion j]

private theorem zero_iff_of_iso {M N : Modules ℓ Y} (y : Y) (e : M ≅ N) :
    IsZero ((fiber ℓ Y y).obj M) ↔ IsZero ((fiber ℓ Y y).obj N) :=
  ⟨fun hz ↦ hz.of_iso ((fiber ℓ Y y).mapIso e).symm,
    fun hz ↦ hz.of_iso ((fiber ℓ Y y).mapIso e)⟩

theorem isZero_fiber_upperStar_iff (M : Modules ℓ X)
    (hM : ProEtale.IsConstructibleModuleObject (coeff ℓ X) M) (y : Y) :
    IsZero ((fiber ℓ X (j y)).obj M) ↔
      IsZero ((fiber ℓ Y y).obj ((j)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M)) := by
  have hN := IsConstructibleModuleObject.upperStar (Profinite.padicAlgClRingObj ℓ) j hM
  exact (isZero_fiber_iff ℓ X (j y) M hM).trans
    ((mem_stalkZeroLocus_iff_of_isImmersion M j y).trans (isZero_fiber_iff ℓ Y y _ hN).symm)

omit [IsImmersion j] in
/-- Ordinary cohomology commutes with pullback along any scheme morphism. -/
def pullOrdinaryIso (K : Db ℓ X) (q : ℤ) :
    (j)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj ((ordinary ℓ X q).obj K) ≅
      (ordinary ℓ Y q).obj ((pull ℓ j).obj K) :=
  (leftDerivedUpperStarHomologyIso (Profinite.padicAlgClRingObj ℓ) j q).app K.obj

/-- Comparison of the vanishing test under an immersion. -/
theorem isZero_stalk_pull_iff (K : Db ℓ X) (y : Y) (q : ℤ) :
    IsZero ((stalk ℓ X (j y) q).obj K) ↔
      IsZero ((stalk ℓ Y y q).obj ((pull ℓ j).obj K)) := by
  exact (isZero_fiber_upperStar_iff ℓ j ((ordinary ℓ X q).obj K) (K.property.2 q) y).trans
    (zero_iff_of_iso ℓ y (pullOrdinaryIso ℓ j K q))

/-- Restriction along an immersion preserves the upper bound without a base field. -/
theorem le_pull (K : Db ℓ X) (n : ℤ) (hK : le ℓ X n K) : le ℓ Y n ((pull ℓ j).obj K) := by
  intro y q hq
  obtain ⟨hq', hd⟩ := hK (j y) q (fun h ↦ hq ((isZero_stalk_pull_iff ℓ j K y q).mp h))
  have hm : Set.MapsTo j.base {y} {j y} := by
    rintro _ rfl
    exact Set.mem_singleton _
  exact ⟨hq', (j.isEmbedding.isInducing.restrict (hm.closure j.continuous)).topologicalKrullDim_le.trans hd⟩

variable {k : Type u} [Field k] (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a]

include a in
/-- Recover the bound at a point of the image, with dimension computed on the target. -/
theorem le_at_image_of_le_pull (K : Db ℓ X) (n : ℤ) (hK : le ℓ Y n ((pull ℓ j).obj K))
    (y : Y) (q : ℤ) (hq : ¬ IsZero ((stalk ℓ X (j y) q).obj K)) :
    q ≤ n ∧ topologicalKrullDim (closure ({j y} : Set X)) ≤ ((n - q).toNat : ℕ∞) := by
  obtain ⟨hq', hd⟩ := hK y q (fun h ↦ hq ((isZero_stalk_pull_iff ℓ j K y q).mpr h))
  exact ⟨hq', (Scheme.Hom.topologicalKrullDim_closure_singleton_apply_le a j y).trans hd⟩

include a in
/-- A covering by two locally closed subschemes detects the upper bound. -/
theorem le_iff_of_cover (i : Z ⟶ X) [IsImmersion i]
    (hc : ∀ x : X, x ∈ Set.range j.base ∨ x ∈ Set.range i.base) (K : Db ℓ X) (n : ℤ) :
    le ℓ X n K ↔ le ℓ Y n ((pull ℓ j).obj K) ∧ le ℓ Z n ((pull ℓ i).obj K) := by
  refine ⟨fun h ↦ ⟨le_pull ℓ j K n h, le_pull ℓ i K n h⟩, fun ⟨hY, hZ⟩ x ↦ ?_⟩
  rcases hc x with ⟨y, rfl⟩ | ⟨z, rfl⟩
  · exact le_at_image_of_le_pull ℓ j a K n hY y
  · exact le_at_image_of_le_pull ℓ i a K n hZ z

theorem immersionSupport : ImmersionSupportStatement.{u} := by
  intro ℓ _ X Y j _ K
  exact ⟨isZero_stalk_pull_iff ℓ j K, le_pull ℓ j K,
    fun _ _ a _ _ i _ hc ↦ le_iff_of_cover ℓ j a i hc K⟩

end Langlands.Geometry.Perverse
