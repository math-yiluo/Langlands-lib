import Langlands.Endoscopy.ECR.ResidualFactor
import Langlands.Representation.Aubert.General.NormalizedFrobenius
import Langlands.Representation.Smooth.ConstituentSupport

/-! # A residual embedding detected by normalized Frobenius reciprocity -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Aubert.General SmoothRep MixedProductTensor
universe u l r v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {P M U : Subgroup G} (d : IsSemidirectDecomposition P M U)
    (hu : IsClosed (U : Set G)) (hδ : IsUnimodularModulus U hu)
    {L : Type l} {H : Type r} [Group L] [Group H] [TopologicalSpace L] [TopologicalSpace H]
    (e : M ≃ₜ* L × H)

/-- A nonzero map into normalized induction in the chosen product coordinates.
The inducing and ambient representations can have carriers larger than the group. -/
def InducedMap (π : SmoothRep.{0,u,v} ℂ G) (A : SmoothRep.{0,l,v} ℂ L)
    (B : SmoothRep.{0,r,v} ℂ H) : Prop :=
  ∃ f : π.representation.IntertwiningMap
    ((normalizedInductionFunctor d hu).obj (pullback e (externalObj (A,B)))).representation, f ≠ 0

namespace InducedMap

local notation "χ" => HaarModulus.closedHalfCharacter U hu P d.le_normalizer
local notation "κ" => HaarModulus.closedInverseHalfCharacter U hu M d.levi_le_normalizer

include hδ in
/-- Descent in independent group and carrier universes. The normalized twist on
induction cancels the inverse twist on the Jacquet module. -/
theorem descent {π : SmoothRep.{0,u,v} ℂ G} {τ : SmoothRep.{0,u,v} ℂ M}
    (f : π.representation.IntertwiningMap ((normalizedInductionFunctor d hu).obj τ).representation)
    (hf : f ≠ 0) :
    ∃ g : ((jacquetFunctor d hu).obj π).representation.IntertwiningMap τ.representation,
      g ≠ 0 := by
  let F := Induction.smoothFrobeniusEquiv P π.representation (inducingRepresentation d hu τ)
    π.isSmooth
  let φ := F f
  have hn : φ ≠ 0 := (LinearEquiv.map_ne_zero_iff F).mpr hf
  have hrel (w : U) (x : π) : φ (π.representation w x) = ((1 : U →* ℂˣ) w : ℂ) • φ x := by
    have hw := Representation.IntertwiningMap.isIntertwining _ _ φ ⟨w,d.unipotent_le w.2⟩ x
    change φ (π.representation w x) = _ at hw
    rw [hw]
    change ((χ ⟨w,d.unipotent_le w.2⟩ : ℂˣ) : ℂ) •
      τ.representation (d.projection ⟨w,d.unipotent_le w.2⟩) (φ x) = _
    rw [closedHalfCharacter_unipotent d hu hδ w, d.projection_unipotent]
    simp
  let q := Jacquet.Localization.lift π.representation U 1 φ.toLinearMap hrel
  have hq (x : π) : q (Jacquet.Localization.mk π.representation U 1 x) = φ x :=
    Jacquet.Localization.lift_mk _ _ _ _ _ _
  have hm (m : M) (x : π) : ((κ m : ℂˣ) : ℂ) • φ (π.representation m x) =
      τ.representation m (φ x) := by
    have hw := Representation.IntertwiningMap.isIntertwining _ _ φ ⟨m,d.levi_le m.2⟩ x
    change φ (π.representation m x) = _ at hw
    rw [hw]
    change ((κ m : ℂˣ) : ℂ) • (((χ ⟨m,d.levi_le m.2⟩ : ℂˣ) : ℂ) •
      τ.representation (d.projection ⟨m,d.levi_le m.2⟩) (φ x)) = _
    rw [closedHalfCharacter_levi d hu, d.projection_levi, smul_smul,
      closedInverseHalf_mul_closedHalf d hu, one_smul]
  let g : ((jacquetFunctor d hu).obj π).representation.IntertwiningMap τ.representation :=
    { toLinearMap := q
      isIntertwining' := fun m => by
        apply Jacquet.Localization.hom_ext
        apply LinearMap.ext
        intro x
        change q (((κ m : ℂˣ) : ℂ) • Jacquet.Localization.mk π.representation U 1
          (π.representation (m : G) x)) = τ.representation m
            (q (Jacquet.Localization.mk π.representation U 1 x))
        rw [map_smul,hq,hq,hm] }
  refine ⟨g,fun he => hn ?_⟩
  ext x
  change φ x = 0
  rw [← hq]
  change g (Jacquet.Localization.mk π.representation U 1 x) = 0
  rw [he]
  rfl

variable {d hu e} {π : SmoothRep.{0,u,v} ℂ G} {A : SmoothRep.{0,l,v} ℂ L}
    {B : SmoothRep.{0,r,v} ℂ H}

include hδ in
/-- A simple product occurs in the normalized Jacquet module in product
coordinates, with the right factor still embedded in the inducing data. -/
theorem residual (h : InducedMap d hu e π A B) (hA : A.IsIrreducible)
    (ha : A.IsAdmissible) (hB : B.HasFiniteLength) :
    ∃ C, ResidualFactor (pullback e.symm ((jacquetFunctor d hu).obj π)) A B C := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := descent d hu hδ f hf
  let j : (pullback e.symm ((jacquetFunctor d hu).obj π)).representation.IntertwiningMap
      (externalObj (A,B)).representation :=
    { toLinearMap := g.toLinearMap
      isIntertwining' := fun p => LinearMap.ext fun x => by
        have hp := Representation.IntertwiningMap.isIntertwining _ _ g (e.symm p) x
        change g (((jacquetFunctor d hu).obj π).representation (e.symm p) x) =
          (externalObj (A,B)).representation (e (e.symm p)) (g x) at hp
        rw [e.apply_symm_apply] at hp
        exact hp }
  have hj : j ≠ 0 := by
    intro he
    apply hg
    ext x
    change j x = 0
    rw [he]
    rfl
  obtain ⟨C,hc,_⟩ := ResidualFactor.of_map hA ha hB j hj
  exact ⟨C,hc⟩

include hδ in
/-- For a finite-length Jacquet module the same occurrence has positive
Jordan–Hölder multiplicity. -/
theorem residual_count (h : InducedMap d hu e π A B) (hA : A.IsIrreducible)
    (ha : A.IsAdmissible) (hB : B.HasFiniteLength)
    (hJ : (pullback e.symm ((jacquetFunctor d hu).obj π)).HasFiniteLength) :
    ∃ C : SmoothRep.{0,r,v} ℂ H, C.IsIrreducible ∧ IsSubrepresentation C B ∧
      0 < IrreducibleGrothendieckProof.compositionMultiplicity
        ⟨pullback e.symm ((jacquetFunctor d hu).obj π),hJ⟩ (externalObj (A,C)) := by
  obtain ⟨C,hc⟩ := h.residual hδ hA ha hB
  exact ⟨C,hc.simple,hc.embedding,(compositionMultiplicity_pos_iff_isSubquotient _ _
    hc.product).mpr hc.occurs⟩

/-- An actual embedding of an irreducible representation supplies the nonzero map. -/
theorem of_embedding {σ : SmoothRep.{0,u,max u v} ℂ G} {R : SmoothRep.{0,l,max u v} ℂ L}
    {S : SmoothRep.{0,r,max u v} ℂ H} (hi : σ.IsIrreducible)
    (h : IsSubrepresentation σ ((normalizedInductionFunctor d hu).obj
      (pullback e (externalObj (R,S))))) : InducedMap d hu e σ R S := by
  obtain ⟨i,hinj⟩ := h
  let : σ.representation.IsIrreducible := hi
  let : Nontrivial σ := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) σ.representation.asModule
  obtain ⟨x,hx⟩ := exists_ne (0 : σ)
  refine ⟨hom i,fun he => hx (hinj ?_)⟩
  rw [he]
  rfl

end InducedMap
end Langlands.Endoscopy.ECR
