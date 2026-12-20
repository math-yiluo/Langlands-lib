import Langlands.Ngo.FramedPullback
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Schematic dominance in étale frames -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u v

namespace Langlands.Ngo

/-- The scheme-theoretic image inclusion is an isomorphism if it becomes one
on an étale cover. On each member we can test this with the base changed map. -/
theorem schematicDominance_of_etaleCover {X Y : Scheme.{u}} (q : X ⟶ Y) [QuasiCompact q]
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) Y)
    (h : ∀ i, IsSchemeTheoreticallyDominant (pullback.snd q (𝒰.f i))) :
    IsSchemeTheoreticallyDominant q := by
  have hi : IsIso q.imageι := by
    apply GroupScheme.RelativeLevi.property_of_etaleCover (MorphismProperty.isomorphisms _) 𝒰
    intro i
    let d := pullback.lift (pullback.fst q (𝒰.f i) ≫ q.toImage) (pullback.snd q (𝒰.f i))
      (show _ ≫ q.imageι = _ ≫ 𝒰.f i by rw [Category.assoc, q.toImage_imageι, pullback.condition])
    apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    apply bot_unique
    refine (d.le_ker_comp _).trans ?_
    rw [show d ≫ pullback.snd q.imageι (𝒰.f i) = _ from pullback.lift_snd _ _ _,
      (h i).ker_eq_bot]
  exact ⟨q.ker.ker_subschemeι.symm.trans q.imageι.ker_eq_bot⟩

namespace FramedMap

variable {S S₀ : Scheme.{u}} {f : S ⟶ S₀} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
  {Y Z : Over S₀} {Y' Z' : Over S} {p : Y ⟶ Z} {q : Y' ⟶ Z'} (h : FramedMap ρ f p q)
  {T R : Over S} (r : R ⟶ T) (z : R ⟶ Z') (s : ρ.F.obj (op T))
  (x : (Over.map f).obj R ⟶ Z)

/-- The universal point in a frame exhibits a pullback of the split target. -/
theorem target_cartesian (hr : IsPullback z.left r.left Z'.hom T.hom)
    (hx : h.target (ρ.F.map r.op s) x = z) :
    IsPullback x.left r.left Z.hom (T.hom ≫ f) := by
  let C := PullbackCone Z.hom (T.hom ≫ f)
  let W (c : C) := Over.mk (c.snd ≫ T.hom)
  let i (c : C) : W c ⟶ T := Over.homMk c.snd rfl
  let a (c : C) : (Over.map f).obj (W c) ⟶ Z := Over.homMk c.fst (by
    change c.fst ≫ Z.hom = (c.snd ≫ T.hom) ≫ f
    rw [c.condition, Category.assoc])
  let b (c : C) := h.target (ρ.F.map (i c).op s) (a c)
  have test (c : C) (m : c.pt ⟶ R.left) (hm : m ≫ r.left = c.snd) :
      m ≫ x.left = c.fst ↔ m ≫ z.left = (b c).left := by
    let j : W c ⟶ R := Over.homMk m (by rw [← Over.w r, ← Category.assoc, hm]; rfl)
    have hj : j ≫ r = i c := Over.OverMorphism.ext hm
    have hh := h.target_natural j (ρ.F.map r.op s) x
    have hs : ρ.F.map j.op (ρ.F.map r.op s) = ρ.F.map (i c).op s := by
      rw [← hj, op_comp, Functor.map_comp]
      rfl
    rw [hx, hs] at hh
    change ((Over.map f).map j ≫ x).left = (a c).left ↔ (j ≫ z).left = (b c).left
    rw [← hh]
    exact ⟨fun e => congrArg Over.Hom.left (congrArg (h.target _) (Over.OverMorphism.ext e)),
      fun e => congrArg Over.Hom.left ((h.target _).injective (Over.OverMorphism.ext e))⟩
  have hb (c : C) : (b c).left ≫ Z'.hom = c.snd ≫ T.hom := Over.w (b c)
  refine IsPullback.of_isLimit' ⟨by rw [Over.w x, ← Category.assoc, Over.w r]; rfl⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun c => hr.lift (b c).left c.snd (hb c)) ?_ ?_ ?_
  · intro c
    exact (test c _ (hr.lift_snd _ _ _)).mpr (hr.lift_fst _ _ _)
  · intro c
    exact hr.lift_snd _ _ _
  · intro c m hm hn
    apply hr.hom_ext
    · rw [hr.lift_fst]
      exact (test c m hn).mp hm
    · rw [hr.lift_snd, hn]

include h in
/-- Quasi-compact schematic dominance transfers from the split map to the
form over a flat base, even if that base is nonreduced. -/
theorem dominant [Flat f] [QuasiCompact p.left] [QuasiCompact q.left]
    [IsSchemeTheoreticallyDominant p.left] : IsSchemeTheoreticallyDominant q.left := by
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  let 𝒱 := 𝒰.pullback₁ Z'.hom
  apply schematicDominance_of_etaleCover q.left 𝒱
  intro j
  let R := Over.mk (𝒱.f j ≫ Z'.hom)
  let r : R ⟶ Over.mk (𝒰.f j) :=
    Over.homMk (𝒰.pullbackHom Z'.hom j) (𝒰.pullbackHom_map Z'.hom j)
  let z : R ⟶ Z' := Over.homMk (𝒱.f j) rfl
  let t := (h𝒰 j).some
  let s := ρ.F.map r.op t
  obtain ⟨x, hx⟩ := (h.target s).surjective z
  have hr : IsPullback z.left r.left Z'.hom (𝒰.f j) := IsPullback.of_hasPullback _ _
  have hb := h.target_cartesian r z t x hr hx
  have : Flat x.left := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Flat) hb.flip (inferInstanceAs (Flat (𝒰.f j ≫ f)))
  change IsSchemeTheoreticallyDominant (pullback.snd q.left z.left)
  rw [← hx]
  let d := h.pullbackIso s x
  have : IsIso d.inv.left := (Over.forget _).map_isIso d.inv
  have w : d.inv.left ≫ pullback.snd p.left x.left =
      pullback.snd q.left (h.target s x).left := Over.w d.inv
  rw [← w]
  infer_instance

end FramedMap
end Langlands.Ngo
