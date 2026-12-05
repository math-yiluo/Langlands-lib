import Langlands.Cohomology.ArtinComparison.BoundedCoveringFibrePoints

/-! # The global point correspondence for a bounded covering algebra -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

variable {X Y R : Over (Spec (.of ℂ))}
variable {j : X ⟶ R} [IsOpenImmersion j.left]
variable {T : TopCat} {π : T ⟶ complexPoints X}
variable {q : Y ⟶ X} [IsAffineHom q.left]
variable (hπ : IsCoveringMap π) (hs : Function.Surjective π)
variable (hf : ∀ x, Finite {t : T // π t = x})
variable (comparison : FiniteGAGAComparison (boundedCoveringSheafScalar j π) j q)

local notation "complexMap" => CategoryTheory.Functor.map (schemePointTopCatFunctor ℂ ℂ)

private theorem boundedCoveringComplexFibreEquiv_restrict
    {x : complexPoints X} {U W : X.left.Opens} (hWU : W ≤ U)
    (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (hxU : x ∈ complexZariskiOpen X U) (hxW : x ∈ complexZariskiOpen X W)
    (t : {t : T // π t = x}) :
    boundedCoveringComplexFibreEquiv hπ hs hf comparison hW ⟨x, hxW⟩ t =
      boundedCoveringComplexFibreEquiv hπ hs hf comparison hU ⟨x, hxU⟩ t := by
  let yW := boundedCoveringComplexFibreEquiv hπ hs hf comparison hW ⟨x, hxW⟩ t
  let yU := boundedCoveringComplexFibreEquiv hπ hs hf comparison hU ⟨x, hxU⟩ t
  have hyW : yW.1 ∈ complexZariskiOpen Y (q.left ⁻¹ᵁ W) :=
    (complexZariskiOpen_mem_map q).mp (yW.2.symm ▸ hxW)
  have hyU : yU.1 ∈ complexZariskiOpen Y (q.left ⁻¹ᵁ U) :=
    (complexZariskiOpen_mem_map q).mp (yU.2.symm ▸ hxU)
  let hpre := q.left.preimage_mono hWU
  have hyWU : yW.1 ∈ complexZariskiOpen Y (q.left ⁻¹ᵁ U) :=
    complexZariskiOpen_mono Y hpre hyW
  have hpreU : IsAffineOpen (q.left ⁻¹ᵁ U) := IsAffineHom.isAffine_preimage _ hU
  let := complexSectionAlgebra Y (q.left ⁻¹ᵁ U)
  apply Subtype.ext
  refine congrArg (fun y : complexZariskiOpen Y (q.left ⁻¹ᵁ U) => y.1)
    ((complexSectionEvaluate_bijective hpreU).injective
      (a₁ := ⟨yW.1, hyWU⟩) (a₂ := ⟨yU.1, hyU⟩) ?_)
  apply AlgHom.ext
  intro b
  rw [complexSectionEvaluate_apply, complexSectionEvaluate_apply]
  change complexLocalValue Y _ b yW.1 = complexLocalValue Y _ b yU.1
  rw [← complexLocalValue_res hpre b hyW]
  unfold yW yU
  rw [boundedCoveringComplexFibreEquiv_eval, boundedCoveringComplexFibreEquiv_eval]
  have hb := ConcreteCategory.congr_hom (comparison.sectionMap_restrict hWU) b
  change comparison.sectionMap W (Y.left.presheaf.map (homOfLE hpre).op b) =
    boundedCoveringRestrict (homOfLE (complexZariskiOpen_mono R (j.left.image_mono hWU)))
      (comparison.sectionMap U b) at hb
  rw [hb]
  rfl

private theorem exists_affineChart (x : complexPoints X) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ complexZariskiOpen X U := by
  have hx : x ∈ complexZariskiOpen X ⊤ := by
    change ((rationalPointEquiv ℂ X).symm x).left (IsLocalRing.closedPoint ℂ) ∈ (⊤ : X.left.Opens)
    exact Set.mem_univ _
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_complexZariskiOpen hx
  exact ⟨U, hU, hxU⟩

private def chosenFibreEquiv (x : complexPoints X) :
    {t : T // π t = x} ≃ {y : complexPoints Y // complexMap q y = x} :=
  let h := exists_affineChart x
  boundedCoveringComplexFibreEquiv hπ hs hf comparison h.choose_spec.1 ⟨x, h.choose_spec.2⟩

/-- The fibre identifications give a bijection of point sets over the covering locus. -/
def boundedCoveringPointEquiv : T ≃ complexPoints Y :=
  (Equiv.sigmaFiberEquiv π).symm.trans
    ((Equiv.sigmaCongrRight (chosenFibreEquiv hπ hs hf comparison)).trans
      (Equiv.sigmaFiberEquiv (complexMap q)))

theorem boundedCoveringPointEquiv_over (t : T) :
    complexMap q (boundedCoveringPointEquiv hπ hs hf comparison t) = π t :=
  (chosenFibreEquiv hπ hs hf comparison (π t) ⟨t, rfl⟩).2

theorem boundedCoveringPointEquiv_apply_affine {U : X.left.Opens}
    (hU : IsAffineOpen U) (t : T) (ht : π t ∈ complexZariskiOpen X U) :
    boundedCoveringPointEquiv hπ hs hf comparison t =
      (boundedCoveringComplexFibreEquiv hπ hs hf comparison hU ⟨π t, ht⟩ ⟨t, rfl⟩).1 := by
  let h := exists_affineChart (π t)
  change (boundedCoveringComplexFibreEquiv hπ hs hf comparison h.choose_spec.1
    ⟨π t, h.choose_spec.2⟩ ⟨t, rfl⟩).1 = _
  have htBoth : π t ∈ complexZariskiOpen X (h.choose ⊓ U) := ⟨h.choose_spec.2, ht⟩
  obtain ⟨W, hW, htW, hWBoth⟩ := exists_isAffineOpen_mem_complexZariskiOpen htBoth
  apply congrArg Subtype.val
  exact (boundedCoveringComplexFibreEquiv_restrict hπ hs hf comparison
    (hWBoth.trans inf_le_left) h.choose_spec.1 hW h.choose_spec.2 htW ⟨t, rfl⟩).symm.trans
    (boundedCoveringComplexFibreEquiv_restrict hπ hs hf comparison
      (hWBoth.trans inf_le_right) hU hW ht htW ⟨t, rfl⟩)

end Langlands.Cohomology.ArtinComparison
