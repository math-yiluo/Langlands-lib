import Langlands.GroupScheme.AlgebraicFundamentalGroupPreimageCentralizer
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCentralProduct
import Langlands.GroupScheme.Reductive.CentralDerivedProductProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof

/-! # The centralizer of the preimage torus in the simply connected cover: proof -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.AlgebraicFundamentalGroup

section General

variable {S : Scheme.{u}}

/-- Commutation of a point `g` with all points of `h : Q ⟶ G` can be tested on the points of `Q`
that come from a quasi-compact, flat, surjective morphism `q : P ⟶ Q`. -/
theorem commute_of_fpqc {G : GroupScheme S} {P Q : Over S} (q : P ⟶ Q)
    [QuasiCompact q.left] [Flat q.left] [Surjective q.left] (h : Q ⟶ G.X) {U : Over S}
    (g : U ⟶ G.X)
    (hg : ∀ (V : Over S) (a : V ⟶ U) (r : V ⟶ P), Commute (a ≫ g) (r ≫ q ≫ h))
    {V : Over S} (a : V ⟶ U) (s : V ⟶ Q) : Commute (a ≫ g) (s ≫ h) := by
  let W : Over S := Over.mk (pullback.fst s.left q.left ≫ V.hom)
  let w : W ⟶ V := Over.homMk (pullback.fst s.left q.left) rfl
  let r : W ⟶ P := Over.homMk (pullback.snd s.left q.left) (by
    rw [← Over.w q, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w s]
    rfl)
  have hroot : w ≫ s = r ≫ q := Over.OverMorphism.ext pullback.condition
  have : Flat w.left := by
    change Flat (pullback.fst s.left q.left)
    infer_instance
  have : Surjective w.left := by
    change Surjective (pullback.fst s.left q.left)
    infer_instance
  have : QuasiCompact w.left := by
    change QuasiCompact (pullback.fst s.left q.left)
    infer_instance
  have : Epi w := Over.epi_of_epi_left _
  have hc := hg W (w ≫ a) r
  have e1 : r ≫ q ≫ h = w ≫ s ≫ h := by
    rw [← Category.assoc, ← hroot, Category.assoc]
  rw [e1] at hc
  change (a ≫ g) * (s ≫ h) = (s ≫ h) * (a ≫ g)
  apply (cancel_epi w).mp
  simpa only [MonObj.comp_mul, Category.assoc] using hc.eq

end General

section Main

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

open CoverPreimage

set_option backward.isDefEq.respectTransparency false in
/-- The centralizer of the image of the preimage torus equals the centralizer of the maximal
torus. -/
theorem torusCentralizer_scInclusion_eq (hG : IsConnectedReductive G) (a : Choice k G) :
    torusCentralizer (T := a.scTorus) (a.scInclusion ≫ a.covering ≫ a.derivedInclusion) =
      torusCentralizer a.inclusion := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have hd := a.isCover.isDerivedSubgroup
  have hπ := a.isCover.isSimplyConnectedCover.isCentralIsogeny
  have : IsClosedImmersion a.derivedInclusion.hom.hom.left := hd.1
  have : Mono a.derivedInclusion.hom.hom := Over.mono_of_mono_left _
  have : IsClosedImmersion a.inclusion.hom.hom.left := a.isMaximal.2.1
  have : Mono a.inclusion.hom.hom := Over.mono_of_mono_left _
  /- A central torus `Z` with `Z × D → G` a central fppf cover. -/
  obtain ⟨Z, D₀, iZ, d₀, -, -, hZ, hiZ, hic, hd₀, hepi⟩ := reductiveCentralDerivedProduct k G hG
  let e := hd₀.isRepresentedBy.isoOfIsRepresentedBy hd.isRepresentedBy
  have he : e.hom ≫ a.derivedInclusion = d₀ :=
    hd₀.isRepresentedBy.isoOfIsRepresentedBy_hom_comp _
  have heq : subgroupProductMap iZ d₀ =
      (Z.X ◁ e.hom.hom.hom) ≫ subgroupProductMap iZ a.derivedInclusion := by
    simp only [subgroupProductMap, MonObj.comp_mul, ← Category.assoc, whiskerLeft_fst,
      whiskerLeft_snd]
    rw [Category.assoc (snd Z.X D₀.X), ← Grp.comp_hom_hom, he]
  have : Epi (subgroupProductMap iZ a.derivedInclusion) := by
    have : Epi ((Z.X ◁ e.hom.hom.hom) ≫ subgroupProductMap iZ a.derivedInclusion) :=
      heq ▸ hepi
    exact epi_of_epi (Z.X ◁ e.hom.hom.hom) _
  have hm := isCentralFppfCover_centralProduct hG hd hZ hic hiZ
  /- `Z` lies in the maximal torus, and `Z × (D ∩ T) → T` is a central fppf cover. -/
  obtain ⟨f, hf⟩ := a.isMaximal.exists_factor_of_commute hZ iZ
    (fun U x y => commute_of_mem_center (hic U x) _)
  have hicT := isCentral_of_comp_mono hic a.inclusion f hf
  have hR := isCentralFppfCover_restrictedProduct iZ a.derivedInclusion hic hm a.inclusion f hf
  have : QuasiCompact (restrictedProduct a.derivedInclusion a.inclusion f hicT).hom.hom.left :=
    hR.quasiCompact
  have : Flat (restrictedProduct a.derivedInclusion a.inclusion f hicT).hom.hom.left := hR.flat
  have : Surjective (restrictedProduct a.derivedInclusion a.inclusion f hicT).hom.hom.left :=
    hR.surjective
  /- The preimage torus maps onto `D ∩ T` by a base change of the central isogeny. -/
  have hDT := subgroupIntersection_isPullback a.derivedInclusion a.inclusion
  have hsc := congrArg (fun φ => φ.hom.hom)
    (subgroupIntersection_condition (a.covering ≫ a.derivedInclusion) a.inclusion)
  simp only [Grp.comp_hom_hom] at hsc
  let pr : a.scTorus.X ⟶ (subgroupIntersection a.derivedInclusion a.inclusion).X :=
    hDT.lift (a.scInclusion.hom.hom ≫ a.covering.hom.hom)
      (subgroupIntersectionSnd (a.covering ≫ a.derivedInclusion) a.inclusion).hom.hom
      (by rw [Category.assoc]; exact hsc)
  have hpr₁ : pr ≫ (subgroupIntersectionFst a.derivedInclusion a.inclusion).hom.hom =
      a.scInclusion.hom.hom ≫ a.covering.hom.hom := hDT.lift_fst _ _ _
  have hpr₂ : pr ≫ (subgroupIntersectionSnd a.derivedInclusion a.inclusion).hom.hom =
      (subgroupIntersectionSnd (a.covering ≫ a.derivedInclusion) a.inclusion).hom.hom :=
    hDT.lift_snd _ _ _
  have hpb : IsPullback a.scInclusion.hom.hom.left pr.left a.covering.hom.hom.left
      (subgroupIntersectionFst a.derivedInclusion a.inclusion).hom.hom.left := by
    have p : a.scInclusion.hom.hom.left ≫ a.covering.hom.hom.left =
        pr.left ≫ (subgroupIntersectionFst a.derivedInclusion a.inclusion).hom.hom.left := by
      simpa only [Over.comp_left] using (congrArg (fun φ => φ.left) hpr₁).symm
    refine IsPullback.of_bot ?_ p
      (subgroupIntersection_isPullback_scheme a.derivedInclusion a.inclusion)
    have e2 : pr.left ≫ (subgroupIntersectionSnd a.derivedInclusion a.inclusion).hom.hom.left =
        (subgroupIntersectionSnd (a.covering ≫ a.derivedInclusion) a.inclusion).hom.hom.left := by
      simpa only [Over.comp_left] using congrArg (fun φ => φ.left) hpr₂
    rw [e2]
    simpa only [Grp.comp_hom_hom, Over.comp_left] using
      subgroupIntersection_isPullback_scheme (a.covering ≫ a.derivedInclusion) a.inclusion
  have := hπ.isFinite
  have : QuasiCompact pr.left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hpb inferInstance
  have : Flat pr.left := MorphismProperty.of_isPullback (P := @Flat) hpb hπ.flat
  have : Surjective pr.left := MorphismProperty.of_isPullback (P := @Surjective) hpb hπ.surjective
  apply le_antisymm
  · /- A point commuting with the preimage torus commutes with `T`. -/
    intro U g hg
    rw [mem_torusCentralizer] at hg ⊢
    intro V b t
    refine commute_of_fpqc (restrictedProduct a.derivedInclusion a.inclusion f hicT).hom.hom
      a.inclusion.hom.hom g (fun V' b' r => ?_) b t
    have hcond := congrArg (fun φ => φ.hom.hom)
      (subgroupIntersection_condition a.derivedInclusion a.inclusion)
    have hf' := congrArg (fun φ => φ.hom.hom) hf
    simp only [Grp.comp_hom_hom] at hcond hf'
    have hsplit : r ≫ (restrictedProduct a.derivedInclusion a.inclusion f hicT).hom.hom ≫
        a.inclusion.hom.hom =
        ((r ≫ fst _ _) ≫ iZ.hom.hom) *
          ((r ≫ snd _ _) ≫ (subgroupIntersectionFst a.derivedInclusion a.inclusion).hom.hom ≫
            a.derivedInclusion.hom.hom) := by
      rw [← Category.assoc, restrictedProduct, comp_centralProduct, MonObj.mul_comp,
        Category.assoc, Category.assoc, hf', Category.assoc, Category.assoc, hcond]
      simp only [Category.assoc]
    rw [hsplit]
    refine Commute.mul_right ?_ ?_
    · exact (commute_of_mem_center (hic V' (r ≫ fst _ _)) _).symm
    · refine commute_of_fpqc pr
        ((subgroupIntersectionFst a.derivedInclusion a.inclusion).hom.hom ≫
          a.derivedInclusion.hom.hom) g (fun V'' b'' r'' => ?_) b' (r ≫ snd _ _)
      have h3 : r'' ≫ pr ≫ (subgroupIntersectionFst a.derivedInclusion a.inclusion).hom.hom ≫
          a.derivedInclusion.hom.hom =
          r'' ≫ (a.scInclusion ≫ a.covering ≫ a.derivedInclusion).hom.hom := by
        rw [← Category.assoc pr, hpr₁]
        simp only [Grp.comp_hom_hom, Category.assoc]
      rw [h3]
      exact hg V'' b'' r''
  · /- The preimage torus maps into `T`. -/
    intro U g hg
    rw [mem_torusCentralizer] at hg ⊢
    intro V b t
    have h4 : t ≫ (a.scInclusion ≫ a.covering ≫ a.derivedInclusion).hom.hom =
        (t ≫ (subgroupIntersectionSnd (a.covering ≫ a.derivedInclusion) a.inclusion).hom.hom) ≫
          a.inclusion.hom.hom := by
      simp only [Grp.comp_hom_hom] at hsc ⊢
      exact (congrArg (fun φ => t ≫ φ) hsc).trans (Category.assoc _ _ _).symm
    rw [h4]
    exact hg V b _

/-- The centralizer in `G` of the image of the preimage torus `U` of a maximal torus `T` in the
simply connected cover of the derived subgroup is `T`. -/
theorem preimageTorusCentralizer : PreimageTorusCentralizerStatement.{u} := by
  intro k _ G hG a
  rw [torusCentralizer_scInclusion_eq hG a]
  exact maximalTorusCentralizer k G hG a.torus a.inclusion a.isMaximal

end Main

end Langlands.GroupScheme.AlgebraicFundamentalGroup
