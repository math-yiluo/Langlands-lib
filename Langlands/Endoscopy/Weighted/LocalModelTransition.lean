import Langlands.Ngo.Endoscopy.MonodromyRealization

/-! # Transition functions on a cover with a decomposition of the double overlap -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open Ngo.EtaleRightTorsor.Monodromy

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section Components
variable {I : Type} {U V : Scheme.{u}} (c : I → (U ⟶ V)) [IsIso (Sigma.desc c)]

private theorem component_covers (x : V) : ∃ i, ∃ y : U, c i y = x := by
  obtain ⟨i, y, h⟩ := (sigmaOpenCover (fun _ : I => U)).exists_eq (inv (Sigma.desc c) x)
  change Sigma.ι (fun _ : I => U) i y = _ at h
  refine ⟨i, y, ?_⟩
  have e := congrArg (fun z => Sigma.desc c z) h
  simpa [← Scheme.Hom.comp_apply] using e

private theorem component_open (i : I) : IsOpenImmersion (c i) := by
  rw [← Sigma.ι_comp_desc c i]
  infer_instance

private theorem exists_component_label {Δ : Type*} (r : I → Δ) :
    ∃ d : LocallyConstant V Δ, ∀ i (y : U), d (c i y) = r i := by
  classical
  choose l y h using component_covers c
  have hl (i : I) (z : U) : l (c i z) = i := by
    have e : Sigma.ι (fun _ : I => U) (l (c i z)) (y (c i z)) = Sigma.ι (fun _ : I => U) i z := by
      apply (Sigma.desc c).isOpenEmbedding.injective
      simpa only [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc] using h (c i z)
    exact congrArg Sigma.fst ((sigmaι_eq_iff (fun _ : I => U) _ _ _ _).mp e)
  refine ⟨⟨r ∘ l, ?_⟩, fun i z => congrArg r (hl i z)⟩
  intro s
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have := component_open c (l x)
  refine ⟨Set.range (c (l x)), ?_, (c (l x)).isOpenEmbedding.isOpen_range, y x, h x⟩
  rintro _ ⟨z, rfl⟩
  change r (l (c (l x) z)) ∈ s
  rwa [hl]

end Components

section Transition
variable {I : Type} {U X Y : Scheme.{u}} (p : U ⟶ X) (q : X ⟶ Y) [Mono q]
    (c : I → (U ⟶ pullback p p)) [IsIso (Sigma.desc c)]
    (a : I → (U ⟶ U)) (h₁ : ∀ i, c i ≫ pullback.fst p p = 𝟙 U)
    (h₂ : ∀ i, c i ≫ pullback.snd p p = a i)

private def overlapMap : pullback (p ≫ q) (p ≫ q) ⟶ pullback p p :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    apply (cancel_mono q).mp
    rw [Category.assoc, Category.assoc, pullback.condition])

omit [IsIso (Sigma.desc c)] in
include h₁ h₂ in
private theorem pair_on_component {T : Over Y} (f g : T ⟶ Over.mk (p ≫ q))
    {W : Scheme.{u}} (u : W ⟶ T.left) (i : I) (h : u ≫ g.left = u ≫ f.left ≫ a i) :
    u ≫ (pair f g).left ≫ overlapMap p q = (u ≫ f.left) ≫ c i := by
  apply pullback.hom_ext
  · have he : (pair f g).left ≫ pullback.fst (p ≫ q) (p ≫ q) = f.left :=
      pullback.lift_fst _ _ _
    rw [Category.assoc, Category.assoc, overlapMap, pullback.lift_fst, he,
      Category.assoc, h₁]
    exact (Category.comp_id _).symm
  · have he : (pair f g).left ≫ pullback.snd (p ≫ q) (p ≫ q) = g.left :=
      pullback.lift_snd _ _ _
    rw [Category.assoc, Category.assoc, overlapMap, pullback.lift_snd, he,
      Category.assoc, h₂, Category.assoc, h]

include h₁ h₂ in
private theorem exists_component_at {T : Over Y} (f g : T ⟶ Over.mk (p ≫ q)) (x : T.left) :
    ∃ i, T.left.fromSpecResidueField x ≫ g.left = T.left.fromSpecResidueField x ≫ f.left ≫ a i := by
  let b := (pair f g).left ≫ overlapMap p q
  let u := T.left.fromSpecResidueField x
  obtain ⟨i, y, hy⟩ := component_covers c (b x)
  have := component_open c i
  have hr : Set.range (u ≫ b) ⊆ Set.range (c i) := by
    rintro _ ⟨t, rfl⟩
    exact ⟨y, by rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hy]⟩
  let v := IsOpenImmersion.lift (c i) (u ≫ b) hr
  have hv : v ≫ c i = u ≫ b := IsOpenImmersion.lift_fac _ _ _
  have hf : b ≫ pullback.fst p p = f.left := by
    unfold b
    rw [Category.assoc]
    simp only [overlapMap, pullback.lift_fst]
    exact pullback.lift_fst _ _ _
  have hg : b ≫ pullback.snd p p = g.left := by
    unfold b
    rw [Category.assoc]
    simp only [overlapMap, pullback.lift_snd]
    exact pullback.lift_snd _ _ _
  refine ⟨i, ?_⟩
  change u ≫ g.left = u ≫ f.left ≫ a i
  have huf : u ≫ f.left = v := by
    rw [← hf, ← Category.assoc, ← hv, Category.assoc, h₁, Category.comp_id]
  rw [← hg, ← Category.assoc, ← hv, Category.assoc, h₂, ← Category.assoc, huf]

include h₁ h₂ in
/-- If the double overlap consists of graphs of automorphisms, any multiplicative
labelling of those graphs gives the transition of a discrete right torsor. The
monomorphism `q` allows changing the presentation of the base by an isomorphism. -/
theorem exists_transition {Δ : Type*} [Group Δ] (m : I → I → I)
    (ha : ∀ i j, a i ≫ a j = a (m i j)) (r : I → Δ) (hr : ∀ i j, r (m i j) = r i * r j) :
    ∃ d : Transition (Over.mk (p ≫ q)) Δ, ∀ {T : Over Y} (f g : T ⟶ Over.mk (p ≫ q))
      (i : I), g.left = f.left ≫ a i → d.val f g = LocallyConstant.const _ (r i) := by
  obtain ⟨l, hl⟩ := exists_component_label c r
  let d : LocallyConstant (pairObj (Over.mk (p ≫ q)) (Over.mk (p ≫ q))).left Δ :=
    l.comap (overlapMap p q).base.hom
  have he {T : Over Y} (f g : T ⟶ Over.mk (p ≫ q)) (x : T.left) (i : I)
      (e : T.left.fromSpecResidueField x ≫ g.left = T.left.fromSpecResidueField x ≫ f.left ≫ a i) :
      readAt d (pair f g) x = r i := by
    let u := T.left.fromSpecResidueField x
    let z := IsLocalRing.closedPoint (T.left.residueField x)
    have h := congrArg (fun b => l (b z)) (pair_on_component p q c a h₁ h₂ f g u i e)
    simp only [Scheme.Hom.comp_apply, u, Scheme.fromSpecResidueField_apply] at h
    exact h.trans (hl i _)
  refine ⟨⟨d, ?_⟩, ?_⟩
  · intro T f g k
    ext x
    obtain ⟨i, hi⟩ := exists_component_at p q c a h₁ h₂ f g x
    obtain ⟨j, hj⟩ := exists_component_at p q c a h₁ h₂ g k x
    have h : T.left.fromSpecResidueField x ≫ k.left =
        T.left.fromSpecResidueField x ≫ f.left ≫ a (m i j) := by
      rw [hj, ← Category.assoc, hi, Category.assoc, Category.assoc, ha]
    rw [LocallyConstant.mul_apply, he f g x i hi, he g k x j hj, he f k x _ h, hr]
  · intro T f g i hi
    ext x
    exact he f g x i (by rw [hi])

end Transition
end Langlands.Endoscopy.Weighted.LocalModel
