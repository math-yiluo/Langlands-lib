import Langlands.AlgebraicGeometry.Stacks.ProperProof

/-! # A proper family covering the field-valued objects of a stack -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Stacks Langlands.AlgebraicGeometry.Stacks.PointGeometry
open Langlands.CategoryTheory

namespace Langlands.Ngo.Hitchin

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace ProperFamily

section Base
variable {B : Scheme.{u}} {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1}}
  {U V : Over B} (ξ : Obj F U) (η : Obj F V)

/-- The image of a family on another test is cut out by isomorphism over the product. -/
theorem preimage_range [∀ T, IsGroupoid (Obj F T)] :
    pt η ⁻¹' Set.range (pt ξ) = (pullback.snd U.hom V.hom) ''
      locus (pull (U := U) (V := Over.mk (pullback.snd U.hom V.hom ≫ V.hom))
        (Over.homMk (pullback.fst U.hom V.hom) pullback.condition) ξ)
        (pull (Over.homMk (pullback.snd U.hom V.hom) rfl) η) := by
  let P := Over.mk (pullback.snd U.hom V.hom ≫ V.hom)
  let i : P ⟶ U := Over.homMk (pullback.fst U.hom V.hom) pullback.condition
  let j : P ⟶ V := Over.homMk (pullback.snd U.hom V.hom) rfl
  ext v
  constructor
  · rintro ⟨u, he⟩
    obtain ⟨W, a, b, w, _, hb, ⟨e⟩⟩ := refine_eq he
    let g : W ⟶ P := Over.homMk (pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm))
      (by change _ ≫ pullback.snd _ _ ≫ _ = _; rw [pullback.lift_snd_assoc, Over.w])
    have h₁ : g ≫ i = a := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    have h₂ : g ≫ j = b := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
    refine ⟨g.left w, ⟨W, g, w, rfl, ⟨?_⟩⟩, ?_⟩
    · refine (cmp i g ξ).symm ≪≫ ?_ ≪≫ cmp j g η
      rw [h₁, h₂]
      exact e
    · change (g ≫ j).left w = v
      rwa [h₂]
  · rintro ⟨_, ⟨W, g, w, rfl, ⟨e⟩⟩, rfl⟩
    exact ⟨_, pt_eq (g ≫ i) (g ≫ j) (cmp i g ξ ≪≫ e ≪≫ (cmp j g η).symm) w⟩

/-- A proper scheme has closed image in a separated stack. -/
theorem closed_range [∀ T, IsGroupoid (Obj F T)] [IsProper U.hom]
    (hs : IsSeparatedStack F) : IsClosed (Set.range (pt ξ)) := by
  apply isClosed_points_iff.mpr
  rintro ⟨V, η⟩
  change IsClosed (pt η ⁻¹' Set.range (pt ξ))
  rw [preimage_range]
  exact (pullback.snd U.hom V.hom).isClosedMap _ (locus_closed hs _ _)

/-- Surjectivity on topological points persists after arbitrary base change. -/
theorem baseChange_surjective [∀ T, IsGroupoid (Obj F T)] (hf : Function.Surjective (pt ξ))
    {D : Scheme.{u}} (d : D ⟶ B) : Function.Surjective
      (pt (F := baseChange F d) (U := (Over.pullback d).obj U) (baseChangePoint F d ξ)) := by
  intro p
  induction p using points_induction with
  | h Y y =>
    let T := (Over.map d).obj Y.base
    let ζ : Obj F T := Y.fiber
    obtain ⟨u, hu⟩ := hf (pt ζ y)
    obtain ⟨W, a, b, w, _, hb, ⟨e⟩⟩ := refine_eq hu
    let Z := Over.mk b.left
    let x : PointFiberPoints F ξ ζ Z := ⟨adjust b ≫ a,
      PseudofunctorPointFiber.pullIso e (adjust b) _ _ rfl (adjust_comp b)⟩
    let x' : PointFiberPoints (baseChange F d) (baseChangePoint F d ξ) Y.fiber Z :=
      (baseChangePointFiberIso F d ξ (T := Y.base) Y.fiber).inv.app (op Z) x
    exact ⟨_, (pt_eq (F := baseChange F d) x'.1 (down Y.base Z) x'.2 w).trans
      (congrArg (pointOf Y) hb)⟩

end Base
end ProperFamily

variable {k : Type u} [Field k]

/-- A family on a proper scheme covering all objects over the base field up to isomorphism. -/
structure ProperFamily (F : LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ᵖ
    Cat.{u+1,u+1}) where
  scheme : Over (Spec (CommRingCat.of k))
  proper : IsProper scheme.hom
  obj : Obj F scheme
  covers : ∀ x : Obj F (Over.mk (𝟙 (Spec (CommRingCat.of k)))),
    ∃ a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ scheme, Nonempty (pull a obj ≅ x)

namespace ProperFamily

variable [IsAlgClosed k] {F : LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ᵖ
    Cat.{u+1,u+1}} (P : ProperFamily F)

theorem surjective [∀ T, IsGroupoid (Obj F T)] (hs : IsSeparatedStack F)
    (ht : LocallyOfFiniteTypeStack F) : Function.Surjective (pt P.obj) := by
  let := P.proper
  obtain ⟨V, η, hη, hv⟩ := ht
  intro p
  obtain ⟨v, rfl⟩ := presentation_surj hη p
  let Z := pt η ⁻¹' Set.range (pt P.obj)
  have hZ : IsClosed Z := (closed_range P.obj hs).preimage (continuous_pointOf _)
  change v ∈ Z
  by_contra h
  obtain ⟨a, ha⟩ := Langlands.AlgebraicGeometry.ClosedRationalPoints.exists_rationalPoint_mem
    (X := V) ⟨Zᶜ, hZ.isOpen_compl⟩ ⟨v, h⟩
  obtain ⟨b, ⟨e⟩⟩ := P.covers (pull a η)
  exact ha ⟨_, pt_eq b a e (IsLocalRing.closedPoint k)⟩

include P in
/-- Properness follows without a smoothness hypothesis on the covering family. -/
theorem isProperStack (hf : IsArtinStack F) (hs : IsSeparatedStack F)
    (ht : LocallyOfFiniteTypeStack F) : IsProperStack F := by
  let := hf.groupoids
  let := P.proper
  have h := P.surjective hs ht
  have := QuasiCompact.compactSpace_of_compactSpace P.scheme.hom
  have := h.compactSpace (continuous_pointOf _)
  exact ⟨hf, hs, finiteType_of_compact ht,
    universallyClosedStack_of_proper_cover P.obj (fun _ d => baseChange_surjective P.obj h d)⟩

end ProperFamily
end Langlands.Ngo.Hitchin
