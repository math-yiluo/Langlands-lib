import Langlands.Ngo.CameralTorus
import Langlands.Ngo.ToralRegularTorsorProof

/-! # Étale local existence of simultaneous frames and cameral lifts -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Ngo.ToralTwist

universe u v w z

set_option backward.isDefEq.respectTransparency false in
/-- Over an open where a map is étale surjective, any test in that open lifts
étale locally, also after base change. -/
private theorem localLiftOfRestrict {Z S : Scheme.{u}} {Y X : Over Z} (p : Y ⟶ X)
    (V : X.left.Opens) [Etale (p.left ∣_ V)] [Surjective (p.left ∣_ V)]
    (f : S ⟶ Z) {T : Over S} (x : T ⟶ (Over.pullback f).obj X)
    (h : (x.left ≫ pullback.fst X.hom f) ⁻¹ᵁ V = ⊤) :
    ∃ (U : Scheme.{u}) (g : U ⟶ T.left), Etale g ∧ Surjective g ∧
      ∃ y : Over.mk (g ≫ T.hom) ⟶ (Over.pullback f).obj Y,
        y ≫ (Over.pullback f).map p = (Over.homMk g rfl : Over.mk (g ≫ T.hom) ⟶ T) ≫ x := by
  let a := x.left ≫ pullback.fst X.hom f
  have hv : Set.range a ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    change t ∈ (x.left ≫ pullback.fst X.hom f) ⁻¹ᵁ V
    rw [h]
    trivial
  let b := IsOpenImmersion.lift V.ι a hv
  let q := p.left ∣_ V
  let g := pullback.fst b q
  let l := pullback.snd b q ≫ (p.left ⁻¹ᵁ V).ι
  have hl : l ≫ p.left = g ≫ a := by
    unfold l g
    rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, ← pullback.condition,
      Category.assoc, IsOpenImmersion.lift_fac]
  have ha : a ≫ X.hom = T.hom ≫ f := by
    unfold a
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ f) (Over.w x)
  have hl' : l ≫ Y.hom = (g ≫ T.hom) ≫ f := by
    rw [← Over.w p, ← Category.assoc, hl, Category.assoc, ha, Category.assoc]
  let y : Over.mk (g ≫ T.hom) ⟶ (Over.pullback f).obj Y :=
    Over.homMk (pullback.lift l (g ≫ T.hom) hl') (pullback.lift_snd _ _ _)
  refine ⟨_, g, inferInstanceAs (Etale (pullback.fst b q)),
    inferInstanceAs (Surjective (pullback.fst b q)), y, ?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (pullback.lift l _ hl' ≫ pullback.lift _ _ _) ≫ pullback.fst X.hom f =
      (g ≫ x.left) ≫ pullback.fst X.hom f
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, hl, Category.assoc]
  · exact (Over.w _).trans (Over.w _).symm

variable {D : Type v} [Group D] {S B : Scheme.{u}} {ρ : EtaleRightTorsor S D}
  {k : Type u} [Field k] {X : Type u} [AddCommGroup X] {I : Type w} {Y : Type z}
  [AddCommGroup Y] {P : RootDatum I X Y} {f : S ⟶ Spec (CommRingCat.of k)}
  {a : D →* P.Aut} [Finite I] {A : ToralTwist f ρ a} {r : B ⟶ S}

set_option backward.isDefEq.respectTransparency false in
private theorem refineFrame [Etale (toralRegularCover k P)] [Surjective (toralRegularCover k P)]
    (c : Over.mk r ⟶ A.base.bundle) (hc : c.left ⁻¹ᵁ A.regular = ⊤)
    {V : Scheme.{u}} (v : V ⟶ B) (s : ρ.F.obj (op ((Over.map r).obj (Over.mk v)))) :
    ∃ (U : Scheme.{u}) (g : U ⟶ V), Etale g ∧ Surjective g ∧
      Nonempty (ρ.F.obj (op ((Over.map r).obj (Over.mk (g ≫ v)))) × LiftOver c (Over.mk (g ≫ v))) := by
  obtain ⟨x, hx⟩ := (A.base.chart s).surjective (parameter c (Over.mk v))
  have h : (x.left ≫ pullback.fst (toralBase k P).hom f) ⁻¹ᵁ toralRegular k P = ⊤ := by
    rw [← A.regular_chart s x, hx]
    exact A.regular_comp hc (Over.homMk v rfl : (Over.map r).obj (Over.mk v) ⟶ Over.mk r)
  obtain ⟨U, g, he, hs, y, hy⟩ := localLiftOfRestrict (toralCover k P) (toralRegular k P) f x h
  let T := (Over.map r).obj (Over.mk v)
  let j : (Over.map r).obj (Over.mk (g ≫ v)) ⟶ Over.mk (g ≫ T.hom) :=
    Over.homMk (𝟙 U) (by simp [T])
  let i : Over.mk (g ≫ T.hom) ⟶ T := Over.homMk g rfl
  let s' := ρ.F.map (j ≫ i).op s
  refine ⟨U, g, he, hs, ⟨s', A.space.chart s' (j ≫ y), ?_⟩⟩
  rw [A.cover_chart, Category.assoc, hy, ← Category.assoc j, A.base.naturality, hx]
  apply Over.OverMorphism.ext
  change ((𝟙 U) ≫ g) ≫ v ≫ c.left = (g ≫ v) ≫ c.left
  rw [Category.id_comp, Category.assoc]

/-- Give the parameter a frame and a lift on one étale cover by refining the
outer trivializing cover over the split regular locus. -/
theorem locally_frame_lift [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y]
    [Module.Finite ℤ Y] [P.IsReduced] (b : P.Base) (hk : GoodCharacteristic k b)
    (c : Over.mk r ⟶ A.base.bundle) (hc : c.left ⁻¹ᵁ A.regular = ⊤) :
    ∃ 𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) B, ∀ i : 𝒰.I₀,
      Nonempty (ρ.F.obj (op ((Over.map r).obj (Over.mk (𝒰.f i)))) × LiftOver c (Over.mk (𝒰.f i))) := by
  obtain ⟨_, _, he, hs, _⟩ := toralRegularTorsorGraph k I X Y P b hk
  obtain ⟨𝒰, h𝒰⟩ := (ρ.pullback r).locally_nonempty
  choose U g hg hsurj hp using fun i => refineFrame c hc (𝒰.f i) (h𝒰 i).some
  refine ⟨Scheme.Cover.mkOfCovers (P := @Etale) 𝒰.I₀ U (fun i => g i ≫ 𝒰.f i) ?_ ?_, hp⟩
  · intro x
    have : Scheme.JointlySurjective (Scheme.precoverage @Etale.{u}) :=
      (fun Q : MorphismProperty Scheme.{u} =>
        (inferInstance : Scheme.JointlySurjective (Scheme.precoverage Q))) @Etale
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
    obtain ⟨z, hz⟩ := Surjective.surj (f := g i) y
    exact ⟨i, z, by rw [Scheme.Hom.comp_apply, hz]⟩
  · intro i
    have : Etale (𝒰.f i) := 𝒰.map_prop i
    infer_instance

end Langlands.Ngo.ToralTwist
