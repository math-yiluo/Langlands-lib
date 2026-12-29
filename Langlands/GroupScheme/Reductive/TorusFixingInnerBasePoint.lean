import Langlands.GroupScheme.Reductive.IsogenyTorusRigidityProof
import Langlands.GroupScheme.AutomorphicActionPointIso
import Langlands.GroupScheme.Rational.InnerDiscrepancy
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # Automorphisms fixing a maximal torus are inner by a torus image -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

namespace TorusFixingInnerBasePoint

/-- The members of an fppf cover form an effective epimorphic family. -/
theorem fppfCover_effectiveEpiFamily {S : Scheme.{u}}
    (𝒰 : Scheme.Cover.{u}
      (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) S) :
    EffectiveEpiFamily 𝒰.X 𝒰.f := by
  apply (Sieve.effectiveEpimorphic_family 𝒰.X 𝒰.f).mp
  apply (Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).mpr
  intro Y
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := Scheme.fppfTopology) (yoneda.obj Y)).isSheafFor _
      𝒰.mem_grothendieckTopology

/-- Sections over the members of an fppf cover agreeing on all overlaps glue to a section
over the base. -/
theorem exists_basePoint_of_fppf_local_points {S : Scheme.{u}} (Y : Over S)
    (𝒰 : Scheme.Cover.{u}
      (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) S)
    (s : ∀ a : 𝒰.I₀, Over.mk (𝒰.f a) ⟶ Y)
    (hs : ∀ (V : Over S) (a b : 𝒰.I₀)
      (g₁ : V ⟶ Over.mk (𝒰.f a)) (g₂ : V ⟶ Over.mk (𝒰.f b)),
      g₁ ≫ s a = g₂ ≫ s b) :
    ∃ x : Over.mk (𝟙 S) ⟶ Y,
      ∀ a : 𝒰.I₀, Over.homMk (𝒰.f a) (by simp) ≫ x = s a := by
  let := fppfCover_effectiveEpiFamily 𝒰
  let e : ∀ a : 𝒰.I₀, 𝒰.X a ⟶ Y.left := fun a => (s a).left
  have he : ∀ {Z : Scheme.{u}} (a b : 𝒰.I₀) (g₁ : Z ⟶ 𝒰.X a)
      (g₂ : Z ⟶ 𝒰.X b), g₁ ≫ 𝒰.f a = g₂ ≫ 𝒰.f b →
      g₁ ≫ e a = g₂ ≫ e b := by
    intro Z a b g₁ g₂ hg
    exact congrArg (fun f => f.left)
      (hs (Over.mk (g₁ ≫ 𝒰.f a)) a b
        (Over.homMk g₁ rfl) (Over.homMk g₂ hg.symm))
  let x₀ := EffectiveEpiFamily.desc 𝒰.X 𝒰.f e he
  have hx₀ : x₀ ≫ Y.hom = 𝟙 S := by
    apply EffectiveEpiFamily.hom_ext 𝒰.X 𝒰.f
    intro a
    rw [← Category.assoc, EffectiveEpiFamily.fac]
    exact (s a).w.trans (Category.comp_id _).symm
  refine ⟨Over.homMk x₀ hx₀, ?_⟩
  intro a
  apply Over.OverMorphism.ext
  exact EffectiveEpiFamily.fac 𝒰.X 𝒰.f e he a

end TorusFixingInnerBasePoint

open TorusFixingInnerBasePoint

set_option maxHeartbeats 800000 in
/-- Let `G` be a reductive group over a scheme `S` with a closed fibrewise maximal torus
`i : T → G`, and let a group `D` act faithfully on `G` so that the image `π(t)` of every torus
point acts as conjugation by `i(t)`. Then every automorphism `σ` of `G` restricting to the
identity on `T` is the action of a single point `x ∈ D(S)`. -/
theorem exists_basePointIso_eq_of_comp_eq {S : Scheme.{u}} {G D : GroupScheme S}
    {T : CommGroupScheme S} (hG : IsReductive G) (i : T.toGrp ⟶ G)
    (hT : RelativeTorus.IsTorus T.toGrp) (hi : IsClosedSubgroup i)
    (hmax : IsFibrewiseMaximalTorus i) (π : T.toGrp ⟶ D) (a : AutomorphicAction D G)
    (ha : a.IsFaithful)
    (hπ : ∀ (V : Over S) (t : V ⟶ T.X) (g : V ⟶ G.X),
      a.act (t ≫ π.hom.hom) g = (t ≫ i.hom.hom) * g * (t ≫ i.hom.hom)⁻¹)
    (σ : G ≅ G) (hσ : i ≫ σ.hom = i) :
    ∃ x : Over.mk (𝟙 S) ⟶ D.X, a.basePointIso x = σ := by
  obtain ⟨hloc, -⟩ := reductiveIsogenyTorusRigidity S G G hG hG T T i i hT hi hmax hT hi hmax
    σ.hom (𝟙 G) (isIsogeny_of_isIso _) (isIsogeny_of_isIso _)
    ⟨𝟙 _, by rw [hσ, Category.id_comp]⟩ ⟨𝟙 _, by rw [Category.comp_id, Category.id_comp]⟩
  obtain ⟨𝒰, h𝒰⟩ := hloc.mp (by rw [hσ, Category.comp_id])
  choose t ht using h𝒰
  have hloc' : ∀ (k : 𝒰.I₀) (W : Over S) (c : W ⟶ Over.mk (𝒰.f k)) (g : W ⟶ G.X),
      a.act (c ≫ t k ≫ π.hom.hom) g = g ≫ σ.hom.hom.hom := by
    intro k W c g
    rw [← Category.assoc, hπ, ht k W c g]
    rfl
  obtain ⟨x, hx⟩ := exists_basePoint_of_fppf_local_points D.X 𝒰
    (fun k => t k ≫ π.hom.hom) (by
      intro V k l g₁ g₂
      apply ha
      intro W w g
      have h₁ := hloc' k W (w ≫ g₁) g
      have h₂ := hloc' l W (w ≫ g₂) g
      simp only [Category.assoc] at h₁ h₂ ⊢
      rw [h₁, h₂])
  refine ⟨x, ?_⟩
  apply Iso.ext
  apply hom_ext_points
  intro V g
  apply Over.OverMorphism.ext
  let 𝒱 := 𝒰.pullback₁ V.hom
  let := fppfCover_effectiveEpiFamily 𝒱
  apply EffectiveEpiFamily.hom_ext 𝒱.X 𝒱.f
  intro k
  let W := Over.mk (𝒱.f k ≫ V.hom)
  let b : W ⟶ V := Over.homMk (𝒱.f k) rfl
  let c : W ⟶ Over.mk (𝒰.f k) :=
    Over.homMk (𝒰.pullbackHom V.hom k) (𝒰.pullbackHom_map V.hom k)
  have hb : (Over.homMk W.hom (by simp) : W ⟶ Over.mk (𝟙 S)) =
      c ≫ (Over.homMk (𝒰.f k) (by simp) : Over.mk (𝒰.f k) ⟶ Over.mk (𝟙 S)) := by
    apply Over.OverMorphism.ext
    exact c.w.symm
  have he : b ≫ g ≫ (a.basePointIso x).hom.hom.hom = b ≫ g ≫ σ.hom.hom.hom := by
    rw [← Category.assoc, ← Category.assoc, AutomorphicAction.comp_basePointIso_hom,
      ← hloc' k W c (b ≫ g)]
    congr 1
    change (Over.homMk W.hom (by simp) ≫ x) = _
    rw [hb, Category.assoc, hx k]
  exact congrArg (fun z => z.left) he

end Langlands.GroupScheme
