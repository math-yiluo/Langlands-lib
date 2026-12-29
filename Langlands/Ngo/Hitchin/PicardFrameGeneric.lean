import Langlands.Ngo.Hitchin.PicardFrameMarks

/-! # Frames on the open complements and at the generic point -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.Ngo.FamilyDisc
open Langlands.AlgebraicGeometry
open scoped Classical

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

section
variable {Y : Scheme.{u}} [IsIntegral Y] {U Z : Over Y}
  [IsOpenImmersion U.hom] [IsSeparated Z.hom]
  (i : Over.mk (Y.fromSpecStalk (genericPoint Y)) ⟶ U)

/-- A section of a separated scheme on an open is determined by its generic value. -/
theorem frame_ext_of_generic (w v : U ⟶ Z) (h : i ≫ w = i ≫ v) : w = v := by
  have : IsDominant (i.left ≫ U.hom) := by
    rw [Over.w]
    change IsDominant (Y.fromSpecStalk (genericPoint Y))
    rw [isDominant_iff, denseRange_iff_closure_range, ← Set.univ_subset_iff]
    have hg : genericPoint Y ∈ Set.range (Y.fromSpecStalk (genericPoint Y)) :=
      ⟨_, Scheme.fromSpecStalk_closedPoint⟩
    rw [← genericPoint_closure Y]
    exact closure_mono (Set.singleton_subset_iff.mpr hg)
  have : IsDominant i.left := IsDominant.of_comp_of_isOpenImmersion i.left U.hom
  have : IsReduced U.left := isReduced_of_isOpenImmersion U.hom
  apply Over.OverMorphism.ext
  exact ext_of_isDominant_of_isSeparated Z.hom ((Over.w w).trans (Over.w v).symm) i.left
    (congrArg (fun f => f.left) h)
end

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]

local notation "R₀" => CommAlgCat.of k k
local notation "Y₀" => curve X R₀
local notation "f₀" => Over.hom (family X (test R₀))

private local instance projectionIso : IsIso f₀ := by
  have : IsIso (test R₀).hom := by
    change IsIso (Spec.map (𝟙 (CommRingCat.of k)))
    infer_instance
  exact inferInstanceAs (IsIso (pullback.snd (test R₀).hom X.hom))

private local instance curveIntegral : IsIntegral (Y₀) :=
  IsIntegral.of_isIso (inv f₀)

/-- The function field point of the family evaluated at the ground field. -/
abbrev genericTest : Over (Y₀) := Over.mk ((Y₀).fromSpecStalk (genericPoint (Y₀)))

variable (s : Finset X.left) (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))

local notation "U₀" => away X R₀ s hs
private abbrev awayDomain : (Y₀).Opens := (f₀) ⁻¹ᵁ (marks X s hs).compl
local notation "V₀" => awayDomain X s hs

theorem generic_mem_away : genericPoint (Y₀) ∈ (V₀) := by
  change (f₀) (genericPoint (Y₀)) ∉ s
  intro h
  let x := (f₀) (genericPoint (Y₀))
  have hx : IsClosed ({x} : Set X.left) := hs ⟨x, h⟩
  have he (y : X.left) : y = x := by
    obtain ⟨z, rfl⟩ := (f₀).surjective y
    exact ((genericPoint_specializes z).map (f₀).continuous).mem_closed hx (Set.mem_singleton x)
  have : Subsingleton X.left := ⟨fun y z => (he y).trans (he z).symm⟩
  have hd := topologicalKrullDim_zero_of_discreteTopology X.left
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 X.hom] at hd
  norm_num at hd

/-- Restriction from a complement of closed marks to the function field. -/
def genericAway : genericTest X ⟶ U₀ :=
  Over.homMk ((V₀).fromSpecStalkOfMem _ (generic_mem_away X s hs))
    (Scheme.Opens.fromSpecStalkOfMem_ι _ _ _)

variable {Z : Over (curve X (CommAlgCat.of k k))}

theorem genericAway_ext [IsSeparated Z.hom] (w v : U₀ ⟶ Z)
    (h : genericAway X s hs ≫ w = genericAway X s hs ≫ v) : w = v := by
  have : IsOpenImmersion (U₀).hom := inferInstanceAs (IsOpenImmersion (V₀).ι)
  exact frame_ext_of_generic (genericAway X s hs) w v h

include hs in
theorem exists_spreadAway [NoetherianSpace X.left] [LocallyOfFiniteType Z.hom]
    (v : genericTest X ⟶ Z) :
    ∃ t : Finset X.left, s ⊆ t ∧ ∃ ht : ∀ x : t, IsClosed ({x.val} : Set X.left),
      ∃ w : away X R₀ t ht ⟶ Z, genericAway X t ht ≫ w = v := by
  obtain ⟨t, hst, ht, he⟩ := exists_marks_inside X (spreadFrame v).domain
    (spreadFrame v).domain.isOpen (spreadFrame v).dense_domain.nonempty s hs
  exact ⟨t, hst, ht, spreadAt v (he t ht (Finset.Subset.refl t)),
    spreadAt_generic v _ (genericAway X t ht)⟩

end Langlands.Ngo.Hitchin.DiscProduct
