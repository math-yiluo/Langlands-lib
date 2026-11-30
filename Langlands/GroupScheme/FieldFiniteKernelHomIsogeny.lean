import Langlands.GroupScheme.AlgClosedFiniteKernelHomIsogeny
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Finite-kernel surjective homomorphisms over fields are isogenies -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme.HomIsogeny

private lemma flat_codescendsAlong_faithfullyFlat :
    RingHom.CodescendsAlong RingHom.Flat RingHom.FaithfullyFlat := by
  refine .mk _ RingHom.Flat.respectsIso fun R S T _ _ _ _ _ h h' ↦ ?_
  rw [RingHom.flat_algebraMap_iff] at h' ⊢
  rw [RingHom.faithfullyFlat_algebraMap_iff] at h
  exact Module.Flat.of_flat_tensorProduct R T S

private instance flat_descendsAlong_fpqc :
    MorphismProperty.DescendsAlong @Flat (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  HasRingHomProperty.descendsAlong_flat flat_codescendsAlong_faithfullyFlat

private lemma pullback_over_map_isPullback
    {S S' : Scheme.{u}} (b : S' ⟶ S) {X Y : Over S} (f : X ⟶ Y) :
    IsPullback ((Over.pullback b).map f).left
      (pullback.fst X.hom b) (pullback.fst Y.hom b) f.left := by
  apply IsPullback.of_right (h₁₂ := pullback.snd Y.hom b) (h₂₂ := Y.hom) (v₁₃ := b)
  · simpa only [Over.pullback_map_left, pullback.lift_snd, Over.w] using
      (IsPullback.of_hasPullback X.hom b).flip
  · simp only [Over.pullback_map_left, pullback.lift_fst]
  · exact (IsPullback.of_hasPullback Y.hom b).flip

/-- Over an arbitrary field, a surjective homomorphism with finite kernel from a proper group
to a smooth, geometrically connected, separated group is an isogeny: finite, flat and
surjective. -/
theorem isIsogeny_of_finite_kernel_of_surjective_of_field {K : Type u} [Field K]
    {G H : Grp (Over (Spec (CommRingCat.of K)))} (f : G ⟶ H)
    (hG : IsProper G.X.hom) (hHs : Smooth H.X.hom) (hHc : GeometricallyConnected H.X.hom)
    (hHsep : IsSeparated H.X.hom) (hk : IsFinite (kernel f).X.hom)
    (hsurj : Surjective f.hom.hom.left) : IsIsogeny f := by
  let : IsProper G.X.hom := hG
  let : Smooth H.X.hom := hHs
  let : GeometricallyConnected H.X.hom := hHc
  let : IsSeparated H.X.hom := hHsep
  let : IsFinite (kernel f).X.hom := hk
  let : Surjective f.hom.hom.left := hsurj
  have hfin : IsFinite f.hom.hom.left := isFinite_of_finite_kernel f
  let Ω : Type u := AlgebraicClosure K
  let b : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let GΩ := (Over.pullback b).mapGrp.obj G
  let HΩ := (Over.pullback b).mapGrp.obj H
  let fΩ : GΩ ⟶ HΩ := (Over.pullback b).mapGrp.map f
  have hsq : IsPullback fΩ.hom.hom.left (pullback.fst G.X.hom b)
      (pullback.fst H.X.hom b) f.hom.hom.left :=
    pullback_over_map_isPullback b f.hom.hom
  have hsurjΩ : Surjective fΩ.hom.hom.left :=
    MorphismProperty.of_isPullback hsq.flip hsurj
  have hGΩ : IsProper GΩ.X.hom := by
    change IsProper (pullback.snd G.X.hom b)
    infer_instance
  have hHsΩ : Smooth HΩ.X.hom := by
    change Smooth (pullback.snd H.X.hom b)
    infer_instance
  have hHcΩ : GeometricallyConnected HΩ.X.hom := by
    change GeometricallyConnected (pullback.snd H.X.hom b)
    infer_instance
  have hHsepΩ : IsSeparated HΩ.X.hom := by
    change IsSeparated (pullback.snd H.X.hom b)
    infer_instance
  have hkΩ : IsFinite (kernel fΩ).X.hom := finite_kernel_baseChange b f
  have hisoΩ : IsIsogeny fΩ :=
    isIsogeny_of_finite_kernel_of_surjective fΩ hGΩ hHsΩ hHcΩ hHsepΩ hkΩ hsurjΩ
  have hflatΩ : Flat fΩ.hom.hom.left := hisoΩ.2.1
  have hb : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) b := by
    dsimp [b]
    exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  let : Surjective b := hb.1.1
  let : Flat b := hb.1.2
  let : QuasiCompact b := hb.2
  have hflat : Flat f.hom.hom.left := by
    apply MorphismProperty.of_isPullback_of_descendsAlong
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsq ?_ hflatΩ
    exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  exact ⟨hfin, hflat, hsurj⟩

end Langlands.GroupScheme.HomIsogeny
