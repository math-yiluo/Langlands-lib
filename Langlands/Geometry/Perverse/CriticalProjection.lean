import Langlands.Geometry.Perverse.CriticalOperations
import Langlands.Geometry.Perverse.SmoothShriek
import Langlands.Geometry.Perverse.PuncturedTests
import Langlands.Geometry.Perverse.ImmersionSupportProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CompactlySupported

/-! # Checking the compact projection bound above critical points -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar k).Prime] {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
    [QuasiCompact Y.hom] [IsSeparated Y.hom]

private lemma immersionAvoiding {Z : Scheme.{u}} (F : Set Z) (hf : F.Finite)
    (x : Z) (hx : x ∉ F) : ∃ (T : Scheme.{u}) (i : T ⟶ Z),
      IsImmersion i ∧ x ∈ Set.range i ∧ ∀ t, i t ∉ F := by
  let C : TopologicalSpace.Closeds Z := ⟨closure {x}, isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let i := I.subschemeι
  have hi : Set.range i.base = closure {x} := by
    rw [show i = I.subschemeι from rfl, I.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  let B := ⋃ z ∈ F ∩ closure {x}, closure ({z} : Set Z)
  have hb : IsClosed B := (hf.inter_of_left _).isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hn : x ∉ B := by
    intro h
    obtain ⟨z, ⟨hz, hxz⟩, hzx⟩ := Set.mem_iUnion₂.mp h
    have e := ((specializes_iff_mem_closure.mpr hxz).antisymm
      (specializes_iff_mem_closure.mpr hzx)).eq
    exact hx (e.symm ▸ hz)
  let U : I.subscheme.Opens := ⟨i ⁻¹' Bᶜ, hb.isOpen_compl.preimage i.continuous⟩
  obtain ⟨y, hy⟩ : x ∈ Set.range i.base := hi.symm ▸ subset_closure (Set.mem_singleton x)
  refine ⟨U.toScheme, U.ι ≫ i, inferInstance, ⟨⟨y, ?_⟩, hy⟩, ?_⟩
  · change i y ∉ B
    rwa [hy]
  · intro z hz
    have hmem : i z.val ∈ closure ({x} : Set Z) := by rw [← hi]; exact Set.mem_range_self _
    exact z.property (Set.mem_iUnion₂.mpr ⟨i z.val, ⟨hz, hmem⟩, subset_closure rfl⟩)

/-- A compact projection bound after restricting the base to an immersion through `x`. -/
def LineBoundAt (p : Y ⟶ X) (B : Db ℓ Y.left) (x : X.left) : Prop :=
  ∃ (S W : Over (Spec (.of k))) (_ : LocallyOfFiniteType S.hom) (_ : QuasiCompact S.hom)
    (_ : IsSeparated S.hom) (_ : LocallyOfFiniteType W.hom) (_ : QuasiCompact W.hom)
    (_ : IsSeparated W.hom) (i : S ⟶ X) (g : W ⟶ Y) (r : W ⟶ S),
    IsImmersion i.left ∧ x ∈ Set.range i.left ∧ IsPullback g r p i ∧
    le ℓ S.left 0 ((boundedConstructibleLowerShriek ℓ r).obj ((pull ℓ g.left).obj B))

omit [Fintype k] in
private lemma le_of_lineBoundAt (p : Y ⟶ X) (B : Db ℓ Y.left)
    (h : ∀ x, LineBoundAt p B x) : le ℓ X.left 0 ((boundedConstructibleLowerShriek ℓ p).obj B) := by
  intro x
  obtain ⟨S, W, _, _, _, _, _, _, i, g, r, _, ⟨s, rfl⟩, sq, hb⟩ := h x
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  let e := (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)).app B
  exact le_at_image_of_le_pull ℓ i.left X.hom _ 0 ((le ℓ S.left 0).prop_of_iso e.symm hb) s

/-- For a relative line it suffices to check the bound through a finite set
containing the image of the critical support. -/
lemma le_lineShriek_of_critical (p : Y ⟶ X) (q : Y.left ⟶ affineLine k)
    (c : IsPullback p.left q X.hom (affineLine k ↘ Spec (.of k))) (B : Db ℓ Y.left)
    (F : Set X.left) (hf : F.Finite) (hc : Set.MapsTo p.left (criticalSupport B) F)
    (h : ∀ x ∈ F, LineBoundAt p B x) : le ℓ X.left 0 ((boundedConstructibleLowerShriek ℓ p).obj B) := by
  apply le_of_lineBoundAt
  intro x
  by_cases hx : x ∈ F
  · exact h x hx
  obtain ⟨T, t, _, ht, ha⟩ := immersionAvoiding F hf x hx
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := ⟨⟩
  have : TopologicalSpace.NoetherianSpace T := t.isEmbedding.isInducing.noetherianSpace
  let S := Over.mk (t ≫ X.hom)
  have : LocallyOfFiniteType S.hom := inferInstanceAs (LocallyOfFiniteType (t ≫ X.hom))
  have : QuasiCompact S.hom := inferInstanceAs (QuasiCompact (t ≫ X.hom))
  have : IsSeparated S.hom := inferInstanceAs (IsSeparated (t ≫ X.hom))
  let i : S ⟶ X := Over.homMk t rfl
  let W := Over.mk (pullback.fst p.left t ≫ Y.hom)
  let g : W ⟶ Y := Over.homMk (pullback.fst p.left t) rfl
  let r : W ⟶ S := Over.homMk (pullback.snd p.left t) (by
    change _ ≫ t ≫ X.hom = _ ≫ Y.hom
    rw [← Category.assoc, ← pullback.condition, Category.assoc, p.w])
  have d : IsPullback g.left r.left p.left i.left := IsPullback.of_hasPullback _ _
  have sq : IsPullback g r p i := IsPullback.of_map (Over.forget _) (Over.OverMorphism.ext d.w) d
  have : IsImmersion g.left := MorphismProperty.of_isPullback d.flip (inferInstanceAs (IsImmersion t))
  have : QuasiCompact g.left := MorphismProperty.of_isPullback d.flip (inferInstanceAs (QuasiCompact t))
  have : LocallyOfFiniteType W.hom := by rw [← g.w]; infer_instance
  have : QuasiCompact W.hom := by rw [← g.w]; infer_instance
  have : IsSeparated W.hom := by rw [← g.w]; infer_instance
  refine ⟨S, W, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, i, g, r, inferInstanceAs (IsImmersion t), ht, sq, ?_⟩
  apply le_lineShriek r (g.left ≫ q) (d.flip.paste_vert c)
  apply le_of_avoids_criticalSupport
  intro z hz
  have hm := hc hz
  change (g.left ≫ p.left) z ∈ F at hm
  rw [d.w] at hm
  exact ha (r.left z) hm

end Langlands.Geometry.Perverse.WeightAmplification
