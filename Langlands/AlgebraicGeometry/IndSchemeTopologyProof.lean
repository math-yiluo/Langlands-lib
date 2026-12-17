import Langlands.AlgebraicGeometry.IndSchemeTopology
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Discrete geometric points and dimension of a presentation -/

universe u v

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.IndSchemePresentation

variable {K : Type u} [Field K] [IsAlgClosed K] {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F)

private theorem ground_hom (K : Type u) [Field K] :
    ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K))).hom =
      𝟙 (Spec (CommRingCat.of K)) := by
  rw [algSpec_obj_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

private theorem stage_injective (n : ℕ) [LocallyOfFiniteType (P.X n).hom] :
    Function.Injective (P.stageValue n) := by
  intro x y h
  apply Over.OverMorphism.ext
  exact ext_of_apply_closedPoint_eq (P.X n).hom ((Over.w x).trans (ground_hom K))
    ((Over.w y).trans (ground_hom K)) h

private theorem stage_discrete (n : ℕ) [LocallyOfFiniteType (P.X n).hom]
    [Finite (P.StagePoints n)] : DiscreteTopology (P.X n).left := by
  have : JacobsonSpace (P.X n).left := LocallyOfFiniteType.jacobsonSpace (P.X n).hom
  apply JacobsonSpace.discreteTopology
  apply (Set.finite_range (P.stageValue n)).subset
  intro z hz
  change IsClosed {z} at hz
  refine ⟨Over.homMk (pointOfClosedPoint (P.X n).hom z hz) ?_, ?_⟩
  · exact (pointOfClosedPoint_comp _ _ _).trans (ground_hom K).symm
  · exact pointOfClosedPoint_apply _ _ _ _

/-- Openness on the ind-scheme is tested on its stages. Finite geometric point
sets at finite type stages give discreteness and dimension at most zero. -/
theorem geometricTopology_spec : GeometricTopologyStatement.{u,v} := by
  intro K _ _ F P
  let _ := P.geometricTopology
  have ho (U : Set (F.obj (CommAlgCat.of K K))) : IsOpen U ↔ ∀ n,
      ∃ V : Set (P.X n).left, IsOpen V ∧
        P.stageValue n ⁻¹' V = P.points n (CommAlgCat.of K K) ⁻¹' U := by
    exact isOpen_iSup_iff
  refine ⟨ho, ?_⟩
  intro hP hfin
  have ht (n : ℕ) : LocallyOfFiniteType (P.X n).hom := (hP n).1
  have hd (n : ℕ) : DiscreteTopology (P.X n).left := stage_discrete P n
  have hdim : P.dim ≤ 0 := iSup_le fun n => topologicalKrullDim_zero_of_discreteTopology _
  refine ⟨discreteTopology_iff_forall_isOpen.mpr ?_, hdim, ?_⟩
  · intro U
    apply (ho U).mpr
    intro n
    exact ⟨P.stageValue n '' (P.points n (CommAlgCat.of K K) ⁻¹' U), isOpen_discrete _,
      Set.preimage_image_eq _ (stage_injective P n)⟩
  · rintro ⟨x⟩
    obtain ⟨n, y, _⟩ := P.exhaustive _ x
    refine hdim.antisymm (le_iSup_of_le n ?_)
    apply Order.krullDim_nonneg_iff.mpr
    exact ⟨⟨{P.stageValue n y}, isIrreducible_singleton, isClosed_discrete _⟩⟩

end Langlands.IndSchemePresentation
