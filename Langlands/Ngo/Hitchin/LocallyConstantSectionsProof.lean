import Langlands.Ngo.Hitchin.LocallyConstantSections
import Langlands.GroupScheme.GenericKernelTorsionTriviality
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Finite étale sections are locally constant on every test -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin

/-- A point of an étale scheme over an algebraically closed field gives
an open section, so every family factors locally through such sections. -/
private theorem locally_point {k : Type u} [Field k] [IsAlgClosed k]
    {F T : Over (Spec (.of k))} [Etale F.hom] (h : T ⟶ F) (x : T.left) :
    ∃ (S : Over (Spec (.of k))) (f : S ⟶ T), IsOpenImmersion f.left ∧ x ∈ Set.range f.left ∧
      ∃ a : Over.mk (𝟙 (Spec (.of k))) ⟶ F, f ≫ h = Over.homMk S.hom ≫ a := by
  have : DiscreteTopology F.left := by
    have hs : _root_.IsDiscrete (Set.univ : Set (Spec (.of k))) := isDiscrete_univ_iff.mpr inferInstance
    exact isDiscrete_univ_iff.mp (F.hom.isDiscrete_preimage hs)
  let y := h.left x
  let a : Over.mk (𝟙 (Spec (.of k))) ⟶ F :=
    Over.homMk (pointOfClosedPoint F.hom y isClosed_singleton)
      (pointOfClosedPoint_comp F.hom y isClosed_singleton)
  have : IsOpenImmersion a.left := isOpenImmersion_of_etale_section F.hom _ (Over.w a)
  let V := h.left ⁻¹ᵁ a.left.opensRange
  let S := Over.mk (V.ι ≫ T.hom)
  let f : S ⟶ T := Over.homMk V.ι rfl
  have hx : x ∈ V := by
    exact ⟨IsLocalRing.closedPoint k, pointOfClosedPoint_apply F.hom y isClosed_singleton _⟩
  refine ⟨S, f, inferInstanceAs (IsOpenImmersion V.ι), ⟨⟨x,hx⟩,rfl⟩, a, ?_⟩
  have hr : Set.range ⇑(f ≫ h).left ⊆ Set.range ⇑a.left := by
    rintro _ ⟨z,rfl⟩
    exact z.property
  let l := IsOpenImmersion.lift a.left (f ≫ h).left hr
  have hl : l ≫ a.left = (f ≫ h).left := IsOpenImmersion.lift_fac _ _ _
  have hw : l = S.hom := by
    calc
      l = l ≫ (a.left ≫ F.hom) := by rw [Over.w]; exact (Category.comp_id _).symm
      _ = S.hom := by rw [← Category.assoc, hl, Over.w]
  apply Over.OverMorphism.ext
  exact hl.symm.trans (congrArg (· ≫ a.left) hw)

theorem locallyConstantSections : LocallyConstantSectionsStatement.{u} := by
  intro k _ _ Y G h T g U hu
  obtain ⟨F,e,_,he,hn⟩ := h
  choose S f hop hmem a ha using locally_point (e T g)
  let 𝒰 : T.left.OpenCover := {
    I₀ := T.left
    X x := (S x).left
    f x := (f x).left
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun x => ⟨x, hmem x⟩, hop⟩ }
  have hm : Sieve.ofArrows S f ∈ Scheme.fppfTopology.over _ T := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage) _
      𝒰.mem_grothendieckTopology
  apply (Scheme.fppfTopology.over _).superset_covering ?_ hm
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro x
  refine hu (S x) (f x) ((e (Over.mk (𝟙 _))).symm (a x)) ?_
  apply (e (S x)).injective
  rw [hn, hn, MulEquiv.apply_symm_apply]
  exact ha x

end Langlands.Ngo.Hitchin
