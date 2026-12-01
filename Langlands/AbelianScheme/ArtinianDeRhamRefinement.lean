import Langlands.AbelianScheme.ArtinianHodgeExact
import Langlands.AbelianScheme.ArtinianHodgeStructureCohomology
import Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeqRefine

/-! # Degree-one de Rham comparison for affine refinements -/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.Modules Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] (B : AbelianScheme (Spec (CommRingCat.of R)))
  (U V : Scheme.AffineOpenCover.{u} B.X.left) [Finite U.I₀] [Finite V.I₀]
  (α : U.I₀ → V.I₀) (hα : ∀ i, coverOpens U i ≤ (𝟙 B.X.left) ⁻¹ᵁ coverOpens V (α i))

private abbrev refinement := schemePullbackH1 (𝟙 B.X.left) (Category.id_comp B.X.hom) α hα

private lemma structureH1Equiv_class {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] (W : Scheme.AffineOpenCover.{u} X) [Finite W.I₀] (a : structureCocycles f W) :
    letI := Fintype.ofFinite W.I₀
    structureH1Equiv f W ((structureBoundaries f W).mkQ a) =
      canonicalClass f (coverOpens W) W.openCover.iSup_opensRange
        (fun i => isAffineOpen_opensRange (W.f i)) 0 (structureCocycleEquiv f W 0 a) := rfl

/-- The projection of a refined de Rham class represents the same actual
structure-sheaf cohomology class. -/
lemma deRhamRefinement_structure (x : H1 B.X.hom V) :
    structureH1Equiv B.X.hom U (toStructureH1 B.X.hom U (refinement B U V α hα x)) =
      structureH1Equiv B.X.hom V (toStructureH1 B.X.hom V x) := by
  let := Fintype.ofFinite U.I₀
  let := Fintype.ofFinite V.I₀
  obtain ⟨z, rfl⟩ := (boundaries B.X.hom V).mkQ_surjective x
  rw [refinement, schemePullbackH1_toStructureH1_class, toStructureH1_class,
    structureH1Equiv_class, structureH1Equiv_class]
  let hV : ∀ i, IsAffineOpen (coverOpens V i) := fun i => isAffineOpen_opensRange (V.f i)
  let hU : ∀ i, IsAffineOpen (coverOpens U i) := fun i => isAffineOpen_opensRange (U.f i)
  let d (i : U.I₀) : coverOpens U i ≤ coverOpens V (α i) := hα i
  rw [canonicalClass_refine B.X.hom (coverOpens V) (coverOpens U) α d
    V.openCover.iSup_opensRange U.openCover.iSup_opensRange hV hU]
  apply congrArg (canonicalClass B.X.hom (coverOpens U) U.openCover.iSup_opensRange hU 0)
  apply Subtype.ext
  funext σ
  let c : cochain B.X.hom (coverOpens V) (unitModule B.X.left) 1 :=
    (structureCocycleEquiv B.X.hom V 0 (forgetFormsCocycle B.X.hom V z)).val
  change pullFunctions (𝟙 B.X.left) (Category.id_comp B.X.hom) α hα 1 z.val.1 σ =
    (refineCochain B.X.hom (coverOpens V) (coverOpens U) α d (unitModule B.X.left)).f 1 c σ
  rw [refineCochain_f_apply]
  rfl

variable [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]

/-- The actual pullback of the identity along a finite affine refinement
induces a bijection on the degree-one de Rham modules. -/
theorem deRhamRefinement_bijective :
    Function.Bijective (refinement B U V α hα) := by
  let r := refinement B U V α hα
  let p := closedFormsPullback (𝟙 B.X.left) (Category.id_comp B.X.hom) α hα
  have hp : Function.Bijective p := closedFormsPullback_refinement_bijective B U V α hα
  have hc (b : closedForms B.X.hom V) :
      r (closedFormClass B.X.hom V b) = closedFormClass B.X.hom U (p b) :=
    schemePullbackH1_closedFormClass (𝟙 B.X.left) (Category.id_comp B.X.hom) α hα b
  obtain ⟨hU, _, _, _⟩ := artinianHodgeExact R B U
  obtain ⟨_, hVsurj, _, _⟩ := artinianHodgeExact R B V
  refine ⟨(LinearMap.ker_eq_bot.mp (bot_unique (fun x hx => ?_))), ?_⟩
  · change r x = 0 at hx
    have h := deRhamRefinement_structure B U V α hα x
    change structureH1Equiv B.X.hom U (toStructureH1 B.X.hom U (r x)) = _ at h
    rw [hx, map_zero, map_zero] at h
    have hz : toStructureH1 B.X.hom V x = 0 := by
      apply (structureH1Equiv B.X.hom V).injective
      exact h.symm.trans (map_zero _).symm
    have hm : x ∈ hodgeF1 B.X.hom V := ker_toStructureH1 B.X.hom V ▸ hz
    obtain ⟨c, rfl⟩ := hm
    have he : p c = 0 := hU ((hc c).symm.trans (hx.trans (map_zero _).symm))
    rw [← map_zero p] at he
    change closedFormClass B.X.hom V c = 0
    rw [hp.1 he, map_zero]
  · intro y
    obtain ⟨x, hx⟩ := hVsurj ((structureH1Equiv B.X.hom V).symm
      (structureH1Equiv B.X.hom U (toStructureH1 B.X.hom U y)))
    have h := deRhamRefinement_structure B U V α hα x
    change structureH1Equiv B.X.hom U (toStructureH1 B.X.hom U (r x)) = _ at h
    rw [hx, LinearEquiv.apply_symm_apply] at h
    have hz : y - r x ∈ (toStructureH1 B.X.hom U).ker := by
      change toStructureH1 B.X.hom U (y - r x) = 0
      rw [map_sub, (structureH1Equiv B.X.hom U).injective h, sub_self]
    rw [ker_toStructureH1] at hz
    obtain ⟨b, hb⟩ := hz
    obtain ⟨c, rfl⟩ := hp.2 b
    refine ⟨x + closedFormClass B.X.hom V c, ?_⟩
    change r (x + closedFormClass B.X.hom V c) = y
    rw [map_add, hc, hb]
    abel

end Langlands.AbelianScheme
