import Langlands.Geometry.Perverse.PuncturePush

/-! # Local dualizability near a puncture and étale base change -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
set_option backward.isDefEq.respectTransparency false

variable {ℓ : ℕ} [Fact ℓ.Prime]

private lemma pullNear {Y D V D' : Scheme.{u}} (g : D ⟶ Y) (a : V ⟶ Y) (g' : D' ⟶ V)
    (m : D' ⟶ D) (hm : m ≫ g = g' ≫ a) (A : Db ℓ Y) (W : D.Opens)
    (hl : IsDualizable ((pull ℓ W.ι).obj ((pull ℓ g).obj A)).obj) :
    IsDualizable ((pull ℓ (m ⁻¹ᵁ W).ι).obj ((pull ℓ g').obj ((pull ℓ a).obj A))).obj := by
  let w := (m ⁻¹ᵁ W).ι
  have h : Set.range (w ≫ m).base ⊆ Set.range W.ι.base := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨m z.val, z.property⟩, rfl⟩
  let v := IsOpenImmersion.lift W.ι (w ≫ m) h
  have hv : v ≫ W.ι = w ≫ m := IsOpenImmersion.lift_fac _ _ _
  exact dualizable_iso (pullSquare hv ((pull ℓ g).obj A) ≪≫
    (pull ℓ w).mapIso (pullSquare hm A)) (dualizable_pull v hl)

variable {k : Type u} [Field k] {X Y T V : Over (Spec (.of k))}

/-- On some smooth locally closed test scheme through `x`, the restriction
of the complex is dualizable on an open containing the inverse image of `Z`. -/
def CleanAt (p : Y ⟶ X) (Z : Set Y.left) (A : Db ℓ Y.left) (x : X.left) : Prop :=
  ∃ (S D : Over (Spec (.of k))) (_ : LocallyOfFiniteType S.hom) (_ : QuasiCompact S.hom)
    (_ : IsSeparated S.hom) (_ : LocallyOfFiniteType D.hom) (_ : QuasiCompact D.hom)
    (_ : IsSeparated D.hom) (i : S ⟶ X) (g : D ⟶ Y) (r : D ⟶ S) (W : D.left.Opens),
    IsImmersion i.left ∧ Smooth S.hom ∧ x ∈ Set.range i.left ∧ IsPullback g r p i ∧
    (∀ z, g.left z ∈ Z → z ∈ W) ∧ IsDualizable ((pull ℓ W.ι).obj ((pull ℓ g.left).obj A)).obj

variable [IsSeparated X.hom]
    [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] [IsSeparated T.hom]
    [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]

lemma CleanAt.pullback {p : Y ⟶ X} {Z : Set Y.left} {A : Db ℓ Y.left} {t : T.left}
    {a : V ⟶ Y} {b : T ⟶ X} {r : V ⟶ T} [Etale b.left]
    (c : IsPullback a r p b) (h : CleanAt p Z A (b.left t))
    {Z' : Set V.left} (hz : Set.MapsTo a.left Z' Z) :
    CleanAt r Z' ((pull ℓ a.left).obj A) t := by
  obtain ⟨S, D, _, _, _, _, _, _, i, g, u, W, hi, hs, ht, d, hw, hl⟩ := h
  obtain ⟨S', _, _, _, l, i', e⟩ := existsChange i b
  obtain ⟨D', _, _, _, g', u', d'⟩ := existsChange r i'
  have e' : IsPullback l.left i'.left i.left b.left := e.map (Over.forget _)
  have : IsImmersion i'.left := MorphismProperty.of_isPullback e' hi
  have : Etale l.left := MorphismProperty.of_isPullback e'.flip ‹Etale b.left›
  have : Smooth S'.hom := by rw [← l.w]; infer_instance
  have ht' : t ∈ Set.range i'.left.base := by rw [Scheme.range_snd_of_isPullback e']; exact ht
  let m := d.lift (g' ≫ a) (u' ≫ l) (by
    rw [Category.assoc, c.w, ← Category.assoc, d'.w, Category.assoc, ← e.w, Category.assoc])
  have hm : m.left ≫ g.left = g'.left ≫ a.left :=
    congrArg (fun f : D' ⟶ Y ↦ f.left) (d.lift_fst _ _ _)
  refine ⟨S', D', ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, i', g', u', m.left ⁻¹ᵁ W, ‹_›, ‹_›, ht', d',
    ?_, pullNear _ _ _ _ hm A W hl⟩
  intro z hv
  apply hw (m.left z)
  change (m.left ≫ g.left) z ∈ Z
  rw [hm]
  exact hz hv

lemma smooth_cancel_etale {S Y X : Scheme.{u}} (s : S ⟶ Y) (f : Y ⟶ X) [Etale f]
    [Smooth (s ≫ f)] : Smooth s := by
  let t := pullback.lift (𝟙 S) s (by simp : 𝟙 S ≫ (s ≫ f) = s ≫ f)
  have : Etale (t ≫ pullback.fst (s ≫ f) f) := by unfold t; rw [pullback.lift_fst]; infer_instance
  have : Etale t := Etale.of_comp t (pullback.fst (s ≫ f) f)
  have h : t ≫ pullback.snd (s ≫ f) f = s := pullback.lift_snd _ _ _
  exact h ▸ (inferInstance : Smooth (t ≫ pullback.snd (s ≫ f) f))

end Langlands.Geometry.Perverse.WeightAmplification
