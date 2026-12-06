import Langlands.AlgebraicGeometry.AlgebraicSpace.EtaleQuasiFinite
import Langlands.AlgebraicGeometry.ProperFibreFiniteSpreading
import Langlands.AlgebraicGeometry.UnramifiedLocus
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk

/-! # Spreading finite étaleness in proper families -/

noncomputable section

universe u

set_option maxHeartbeats 800000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.UnramifiedLocus

namespace Langlands.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- The intersection of the smooth locus with the formally unramified locus. -/
def etaleLocus (f : X ⟶ Y) [LocallyOfFinitePresentation f] : X.Opens :=
  f.smoothLocus ⊓ unramifiedLocus f

lemma etale_etaleLocus (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    Etale ((etaleLocus f).ι ≫ f) := by
  have : Smooth ((etaleLocus f).ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ => x.2.1
  have : FormallyUnramified ((etaleLocus f).ι ≫ f) := by
    have hle : etaleLocus f ≤ unramifiedLocus f := inf_le_right
    let i := X.homOfLE hle
    have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (X.homOfLE hle))
    have : Etale i := inferInstance
    have hi : FormallyUnramified (i ≫ (unramifiedLocus f).ι ≫ f) :=
      MorphismProperty.comp_mem @FormallyUnramified i ((unramifiedLocus f).ι ≫ f)
        inferInstance inferInstance
    rwa [← Category.assoc, Scheme.homOfLE_ι] at hi
  exact Etale.of_formallyUnramified_of_flat ((etaleLocus f).ι ≫ f)

private lemma overPullback_map_isPullback {B T : Scheme.{u}} (t : T ⟶ B)
    {X Z : Over B} (f : X ⟶ Z) :
    IsPullback (pullback.fst X.hom t) ((Over.pullback t).map f).left f.left
      (pullback.fst Z.hom t) := by
  apply IsPullback.of_bot (t := IsPullback.of_hasPullback Z.hom t)
  · simpa only [Over.w, Over.pullback_map_left, pullback.lift_snd] using
      IsPullback.of_hasPullback X.hom t
  · simp

private lemma mem_etaleLocus_of_etale_baseChange {B T : Scheme.{u}} (t : T ⟶ B)
    [Flat t] [IsPreimmersion t] {X Z : Over B} (f : X ⟶ Z)
    [LocallyOfFinitePresentation f.left] [Etale ((Over.pullback t).map f).left]
    (x : ((Over.pullback t).obj X).left) :
    pullback.fst X.hom t x ∈ etaleLocus f.left := by
  let g := ((Over.pullback t).map f).left
  let a := pullback.fst X.hom t
  let b := pullback.fst Z.hom t
  have h := overPullback_map_isPullback t f
  change IsPullback a g f.left b at h
  constructor
  · have : Flat a := MorphismProperty.pullback_fst _ _ ‹Flat t›
    have : Flat b := MorphismProperty.pullback_fst _ _ ‹Flat t›
    have : IsPreimmersion a := inferInstanceAs (IsPreimmersion (pullback.fst X.hom t))
    have : IsPreimmersion b := inferInstanceAs (IsPreimmersion (pullback.fst Z.hom t))
    have : IsIso (a.stalkMap x) := isIso_stalkMap_of_flat_isPreimmersion a x
    have : IsIso (b.stalkMap (g x)) := isIso_stalkMap_of_flat_isPreimmersion b (g x)
    have hs : (g.stalkMap x).hom.FormallySmooth := g.mem_smoothLocus.mp (by
      rw [g.smoothLocus_eq_top]
      trivial)
    have ha : ((a ≫ f.left).stalkMap x).hom.FormallySmooth ↔
        (f.left.stalkMap (a x)).hom.FormallySmooth := by
      rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp]
      exact RingHom.FormallySmooth.respectsIso.cancel_right_isIso
        (f.left.stalkMap (a x)) (a.stalkMap x)
    have hb : ((g ≫ b).stalkMap x).hom.FormallySmooth ↔
        (g.stalkMap x).hom.FormallySmooth := by
      rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp]
      exact RingHom.FormallySmooth.respectsIso.cancel_left_isIso
        (b.stalkMap (g x)) (g.stalkMap x)
    have hstalk : (f.left.stalkMap (a x)).hom.FormallySmooth ↔
        (g.stalkMap x).hom.FormallySmooth := by
      rw [← ha, ← hb, h.w]
    exact f.left.mem_smoothLocus.mpr (hstalk.mpr hs)
  · change x ∈ a ⁻¹ᵁ unramifiedLocus f.left
    rw [← unramifiedLocus_of_isPullback h]
    exact (le_unramifiedLocus g (W := ⊤) inferInstance) (by trivial)

/-- Let `f : X ⟶ Z` be a morphism over `B` that is locally of finite presentation,
with `X` proper and `Z` separated over `B`. If its pullback along a flat
preimmersion `t : T ⟶ B` is étale, then each `s : T` has an open neighbourhood
`V` of `t s` such that the pullback of `f` along any `W ⟶ B` with range in `V`
is finite étale. -/
theorem exists_open_finiteEtale_of_baseChange {B T : Scheme.{u}} (t : T ⟶ B)
    [Flat t] [IsPreimmersion t] {X Z : Over B} (f : X ⟶ Z)
    [IsProper X.hom] [IsSeparated Z.hom] [LocallyOfFinitePresentation f.left]
    [Etale ((Over.pullback t).map f).left] (s : T) :
    ∃ V : B.Opens, t s ∈ V ∧
      ∀ {W : Scheme.{u}} (v : W ⟶ B), Set.range v ⊆ V →
        Etale ((Over.pullback v).map f).left ∧ IsFinite ((Over.pullback v).map f).left := by
  obtain ⟨V, hs, _, hV⟩ :=
    exists_affine_baseOpen_preimage_le X.hom (t s) (etaleLocus f.left) (by
      intro x hx
      obtain ⟨x', rfl, _⟩ := Scheme.Pullback.exists_preimage_pullback x s hx
      exact mem_etaleLocus_of_etale_baseChange t f x')
  refine ⟨V, hs, fun {W} v hv => ?_⟩
  let a := pullback.fst X.hom v
  let g := ((Over.pullback v).map f).left
  let U := etaleLocus f.left
  have htop : a ⁻¹ᵁ U = ⊤ := by
    apply top_unique
    intro x _
    apply hV
    change X.hom (pullback.fst X.hom v x) ∈ V
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact hv ⟨_, rfl⟩
  have : IsIso (a ⁻¹ᵁ U).ι := by
    rw [htop]
    exact (Scheme.topIso _).isIso_hom
  have he : Etale ((a ⁻¹ᵁ U).ι ≫ g) :=
    MorphismProperty.of_isPullback (P := @Etale)
      ((isPullback_morphismRestrict a U).paste_vert (overPullback_map_isPullback v f))
      (etale_etaleLocus f.left)
  have : Etale g :=
    (MorphismProperty.cancel_left_of_respectsIso (P := @Etale) (a ⁻¹ᵁ U).ι g).mp he
  have : IsProper (f.left ≫ Z.hom) := (Over.w f).symm ▸ inferInstanceAs (IsProper X.hom)
  have : IsProper f.left := IsProper.of_comp f.left Z.hom
  have : IsProper g :=
    MorphismProperty.of_isPullback (P := @IsProper) (overPullback_map_isPullback v f) inferInstance
  have : LocallyQuasiFinite g := locallyQuasiFinite_of_etale g
  exact ⟨inferInstance, IsFinite.of_isProper_of_locallyQuasiFinite g⟩

end Langlands.AlgebraicGeometry
